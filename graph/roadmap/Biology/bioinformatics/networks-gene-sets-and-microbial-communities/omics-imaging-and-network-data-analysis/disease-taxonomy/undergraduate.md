# Undergraduate disease taxonomy: count episodes, not paths

Two branches of a classification report seven and six episodes. Can a report of nine episodes at their common root be correct? Follow one invented example from observation to concept, then compare two very different kinds of subtype: one specified by a classification and one suggested by clustering.

## Before starting

Bring sets (union, intersection and cardinality), simple graphs and introductory statistics (frequencies, means and distance on a number line). In order: normalize labels; read a hierarchy; specify and audit a count; propose a cluster; defend the capstone. By the end you should be able to explain what has been counted, correct a double count, and say what evidence your subtype proposal lacks. All data and codes below are invented.

[Buffalo’s training outline](https://medicine.buffalo.edu/departments/biomedical-informatics/divisions/biomedical-ontology.html) distinguishes basic biomedical terminology from graduate ontology development. Its [BMI 508 schedule, September 26 and October 24](https://ncorwiki.buffalo.edu/index.php?title=Biomedical_Ontology_2016&oldid=68292) distinguishes disease from diagnosis and types from instances. The counting exercises use [MIT 6.042J, Fall 2010](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/pages/syllabus/), not a clinical coding manual.

## 1. What does a label refer to?

**Starting skill: sets and functions.** A patient observation records a finding on an occasion. A phenotype label is the expression used for an observable feature. A disease concept is a class with a stated membership criterion. A terminology code is an identifier in a particular vocabulary release. A proposed subtype is a hypothesis about a finer grouping, possibly discovered from data rather than defined in the terminology. An episode is our counting unit, not a person, a label or a row.

For this exercise a release-specific dictionary is a partial function $d$ from labels or codes to concepts; lookup keys include vocabulary, release and context. Two defined keys are synonyms **in this dictionary** when their images agree. The invented code `Amber` and the alternate label “striped finding” both denote $X$ here. Two records of that finding on one episode yield one direct concept annotation, not two episodes. If a term has several meanings in context, leave it unresolved rather than inventing a unique image. A feature alone does not diagnose a disease. See [SKOS Reference §§5–6, lexical labels and notations](https://www.w3.org/TR/2009/REC-skos-reference-20090818/#labels); [WHO’s ICD overview](https://www.who.int/standards/classifications/classification-of-diseases) illustrates the reporting role of a classification, not a partition of causes.

## 2. How many parents can a concept have?

**Prerequisite: unit 1 and directed edges.** Draw $R\to A$, $R\to B$, $A\to X$ and $B\to X$, parent first. Each edge in this drawing means every child instance qualifies for the parent. A rooted tree has one parent per nonroot vertex and one path from the root to each vertex. This rooted directed acyclic graph (DAG) has no directed cycle, but $X$ has two parents: a polyhierarchy. Trace both paths. Erase $B\to X$ to get a tree: what inference disappears? A direct $X$ annotation no longer implies $B$ by a path. That is a change in meaning, not a harmless redrawing.

The transitive inference is inherited membership along validated edges, not that every ancestor is an *immediate* parent. A co-occurrence graph projected from episode records means something else: shared observations can produce an edge without either concept causing the other. [Peng, Jiang and Radivojac §§3.1–3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC6022688/) specify the edge orientation and annotation inheritance.

## 3. Agree on a counting rule

**Prerequisite: units 1–2.** Fix the eligible episode population and window, release and dictionary, allowed inclusion edges, and a missing-annotation policy. Keep positive annotations; do not silently code an unrecorded finding as negative. Take the union of ancestor sets within each episode, including each direct concept itself. Count that episode once per supported concept. See [episode support](episode-support.md) for the exact definition. The report must say whether unannotated episodes remain in the eligible denominator. Different windows or units can yield different totals with the same terminology.

**Exercise.** A log has two identical label rows on one eligible episode, and a second eligible episode has no annotations. The first episode has one positive $X$ membership; the positive $X$ count is one, with two eligible episodes. Counting rows gives two positives; counting only annotated episodes gives a different denominator. Neither implements this rule.

## 4. Discover a candidate subtype without naming a cause

**Prerequisite: unit 1, means and absolute distance.** In a separate synthetic dataset, a measured phenotype score takes values $1,3,8,10$, each on two episodes. Try two clusters: start centers at 1 and 10; assign each episode to its nearest center (lower center on ties), then replace each center by its cluster mean. The low pair of values has mean 2 and the high pair mean 9. Their midpoint is 5.5; reassigning changes nothing. Each cluster has four episodes. These are proposed descriptive subtypes, not established disease classes. The method is a one-dimensional instance of the centroid clustering used in [Tibshirani and Walther, *Cluster Validation by Prediction Strength*, §2](https://stat.uw.edu/wxs/Stat592-w2011/Literature/tibshirani-walther-prediction-strength-2005.pdf) ([*Journal of Computational and Graphical Statistics* 14 (2005), 511–528](https://doi.org/10.1198/106186005X59243)).

**Challenge.** Suppose one instrument was used only on low-score episodes and another only on high-score episodes. The identical histogram and assignments fit an instrument effect as well as a disease distinction. Even perfect repeatability of the calculation cannot separate those explanations.

## Capstone: reconcile the two reports

Use units 1–3. In the drawn DAG the *disjoint, exhaustive episode atoms* are $A$-only, $B$-only and $X$, with counts $(3,2,4)$. There are no root-only or unannotated episodes here, and $X$ accounts for the entire intersection. Identify what each subtotal includes before adding it:

- $A$ contains its three exclusive episodes and the four shared ones: $3+4=7$.
- $B$ contains its two exclusive episodes and the same four: $2+4=6$.
- Adding gives $13$. Each exclusive episode occurs once in that sum and each shared episode twice. Subtract the four extra occurrences: $7+6-4=9$, also $3+2+4=9$.

This is [two-set inclusion–exclusion, §11.8](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf). **Remove the coverage hypothesis:** add one root-only episode. The child subtotals and their overlap stay fixed; the union still has nine episodes but the root now has ten. Why not always subtract the count of a child named $X$? The correction is the *actual intersection*, which may include other episodes.

**Frontier exercise (empirical, not an open theorem).** Would the low/high score split reproduce on a second instrument? Using the held-out comparison in [Tibshirani and Walther (2005), §2](https://stat.uw.edu/wxs/Stat592-w2011/Literature/tibshirani-walther-prediction-strength-2005.pdf), freeze the score and centers, obtain genuinely held-out measurements under both instruments, and compare co-membership with an independently fitted grouping. Replication would answer a stability question, not identify an etiology.

**Exit to the [graduate course](graduate.md).** Bring a typed dictionary, an oriented DAG, a disjoint atomic histogram, and a counterexample to naive addition. Be able to distinguish cluster membership from a mechanism. The graduate route adds partial orders, linear maps and external validation to determine *which* old comparisons can survive a classification change.
