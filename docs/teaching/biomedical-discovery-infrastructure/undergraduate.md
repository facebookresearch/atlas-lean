# Biomedical discovery infrastructure: what did we count?

Two files report a total of four rows. Did the instruments make four measurements? This course reconstructs a small study whose second release changes its units and repeats one observation. The final deliverable is a dictionary that someone else can use to reproduce the count without guessing what a row means.

**Entry:** discrete mathematics (sets, functions, finite sums) and basic data tables. No SQL, biology or Lean required. **Exit:** identify a row's grain and keys, normalize a value using the correct dictionary, distinguish missing from absent, predict join multiplicities, choose a denominator, and trace a summary back to its contributing observations. The [graduate course](graduate.md) uses these skills and adds relational algebra and elementary logic.

[Harvard DBMI's area description](https://dbmi.hms.harvard.edu/research-areas/biomedical-discovery-infrastructure) motivates joint analysis of heterogeneous data and respect for patient choices; it is not a syllabus or a proof. The course concerns infrastructure, not diagnosis, clinical meanings of code crosswalks (Taxonomy of Disease), or longitudinal evaluation (Learning Health Systems). All identifiers below denote invented study objects; no access is requested or tested.

## The two releases

A study unit is what the study counts once when it counts units. An observation is one measurement occasion on a unit. Here the units are two invented image tiles, `u` and `v`; one tile can have two distinct assays. A spot is the common count unit. Keys `a`, `b`, `c` identify measurement occasions across both releases by stipulation, not by matching equal values.

| Release and dictionary | Raw observation key | Tile | Raw value | Field meaning |
|---|---|---|---:|---|
| A / alpha | a | u | 4 | spots |
| A / alpha | c | v | 8 | spots |
| B / beta | b | u | 3 | pairs of spots |
| B / beta | c | v | 4 | pairs of spots |

## Course sequence

Each unit has a test you can do on paper. [The reuse/gap ledger](ledger.md) distinguishes the checked ingredients from the application in each unit.

1. **Name the grain.** Starting from sets and functions, write `unit : observation → tile`. Here `unit(a)=unit(b)=u` but `a≠b`. Projecting the three observation keys onto tiles gives two units. Exercise: if tile is substituted for observation key, which measurement of `u` should survive? Neither choice preserves both occasions.
2. **Give every column a type and a key.** After unit 1, design a schema (field names, allowed values, missingness, and key). Within a release, equality on the declared observation key must imply equality on all data fields; an occurrence count is a different constraint. Test the key by comparing pairs of rows. Raw value `4` occurs for different observations in the two versions. A key unique within one file need not identify the same occasion in another. Read [functional dependencies](../../../blueprint/roadmap/ComputerScience/databases/functional-dependencies/holds-in.md) and [tuples over a schema](../../../blueprint/roadmap/ComputerScience/databases/relational-algebra/is-over.md).
3. **Decode before comparing.** After unit 2, a versioned dictionary is a function of **both** version and field/code. Here the counts decode as `alpha(n)=n` and `beta(n)=2n`; both copies of `c` decode to eight spots. To reconcile overlapping releases, keep one row per stable observation key only if its tile, decoded value and unit agree; retain both source pointers. Reject disagreements rather than choosing the last row. Exercise: omit the version and both raw fours look alike, although one means four spots and the other eight.
4. **Separate three kinds of zero.** After unit 3, model the table as a partial map from observation keys to rows, and the value *inside* a row as optional. In a separate example a scan log contains `(d,missing)` and `(e,0)` but no row for `f`. There are two rows: `d` has a missing value and `e` has a known value of zero. The missing value is not zero. No row for `f` says nothing about whether a scan occurred unless the log is known complete. Compare [W3C's row and cell models, §§4.4–4.5](https://www.w3.org/TR/2015/REC-tabular-data-model-20151217/).
5. **Count witnesses or test existence?** After units 1–4, a set records membership; a bag records multiplicities. A join pairs every left occurrence with every matching right occurrence. An existence filter keeps the original left occurrence once if there is any witness. Predict the output **before** doing the [capstone](#capstone-dictionary-and-count-trace). Drop the hypothesis “at most one matching grant per tile” and a projected join need not equal the filter. `DISTINCT value` is not a repair: two genuine measurements of four would collapse. Read [bag algebra](../../../blueprint/roadmap/ComputerScience/databases/bags-and-nulls/bag-relations-and-bag-relational-algebra.md) and the [eligible observation bag](../../../blueprint/roadmap/ComputerScience/databases/data-exchange/release-aware-analysis/eligible-observation-bag.md).
6. **Declare the denominator and draw the trace.** After unit 5, the numerator and denominator must refer to named grains. In the capstone at time four: spots per eligible measurement = `18/3 = 6`; spots per represented eligible tile = `18/2 = 9`. Neither is a mean over tiles not represented in the source. An empty denominator gives no mean. Hand a partner the field dictionary and lineage below, without the answers; ask them to reconstruct the count and explain why five is wrong.

## Capstone: dictionary and count trace

| Item | Dictionary entry / contract |
|---|---|
| Source row | `(release, local observation key)` is a pointer. Within each frozen release it identifies one row. Keep it after reconciliation. |
| Observation and tile | A stable occasion key names the same event across releases; a tile names a study unit. Neither a value nor a row position identifies an occasion. |
| Value | Nonnegative integer or missing. Alpha counts spots; beta counts pairs. Preserve missing under decoding; never insert rows for absent keys. |
| Grant | An invented tuple `(tile, purpose, start, end)` interpreted at query time in integer ticks. Equal tuples can occur twice. A match requires the same tile and purpose and `start ≤ t < end`. |
| Outputs | `n_obs`: number of eligible measurement occasions (known or missing). `n_value`: eligible occasions with known values. `spots`: sum of known eligible spot counts, zero for an empty sum. `n_tile`: distinct tiles among eligible occasions. Record the chosen denominator separately. |

**Trace.** Decode the four source rows. The keys and their source pointers are `a ← A:a`, `b ← B:b`, `c ← {A:c, B:c}`. The two copies of `c` agree after decoding, so the normalized relation is `(a,u,4), (b,u,6), (c,v,8)`. It has three observations, not four. Merely concatenating the two decoded files counts `c` twice. This reconciliation assumes the two sources name the same occasion and agree on the eligibility rule; it does not turn permission from one source into permission for another.

For purpose `study`, take two copies of `(u,study,0,5)` and one `(v,study,0,10)`. At time four, the **bag join** emits `a,a,b,b,c`, with sum `4+4+6+6+8 = 28`. The **existence filter** emits `a,b,c`, with sum `4+6+8 = 18`. Thus the auditable summary is `(n_obs,n_value,spots,n_tile)=(3,3,18,2)`: `a` and `b` each contribute one to `n_obs`, `c` contributes one despite its two source pointers. Record the two release and dictionary versions, query rule, time and purpose with that count. A trace explains how a value was produced; possession of a trace does not authorize its use.

## Frontier exercise: can someone else read the dictionary?

**Empirical question, not an open theorem.** [W3C, *Model for Tabular Data and Metadata on the Web*, 17 December 2015, §§4.2–4.6 and 6.6](https://www.w3.org/TR/2015/REC-tabular-data-model-20151217/) describes validation of annotated tables. Does an explicit grain, key, version and missing marker reduce disagreement between readers of a toy release? Give readers unseen invented tables with and without those annotations; score their counts and denominators against a prespecified answer key. Report the number of agreements out of the number attempted for each condition. The comparison would answer a question about those readers and tasks, not validate real biomedical data. This course reports no observed effect.

## Readings for course design

- [CMU 15-445/645, Fall 2024 schedule](https://15445.courses.cs.cmu.edu/fall2024/schedule.html): lectures 1–2 on the relational model and SQL, 11–12 on aggregation and joins. [PostgreSQL 16 §9.23.1](https://www.postgresql.org/docs/16/functions-subquery.html) gives the multiple-match `EXISTS` example behind unit 5.
- [University of Georgia, Health Informatics I](https://bulletin.uga.edu/Course/Details/41211), Course Objectives on data sources, flow and coding systems; Topical Outline on data types and standards. [Harvard MMSc curriculum](https://dbmi.hms.harvard.edu/education/masters-program/mmsc-bmi-curriculum), BMI 701, supplies the biomedical-data motivation. The toy files are not course data from any of these institutions.
