# Microbial genomics: finite-population rarefaction and its limits

If two of three recorded site-visits are selected, what family count should one expect before seeing which two? This graduate course changes the mathematical object: from the union of a particular prefix to an average over a specified sampling design. Nothing random has to be assumed about how the fixed table was made.

**Entry.** Finite probability, conditional expectation on a finite partition, statistical inference, and the [undergraduate exit skills](undergraduate.md): distinguish an incidence row from a composition, compute prevalence and overlap, and update observed pan and core sets. **Exit.** Derive design-based family probabilities, calculate count expectations without an independence shortcut, quantify the effect of a recording change, and say precisely what an extrapolation would assume.

## 1. Count subsets, not independent draws

Fix $N\ge1$ distinct row indices, a finite family universe $F$, and an assessed binary entry for every row and family. Let $D_f$ be the indices recording $f$, with $d_f=|D_f|$. Select a uniformly random unordered $k$-subset $T$ of those indices, without replacement, with $1\le k\le N$. Equal row contents do not identify row indices. All $\binom Nk$ choices have the same probability; use $\binom nk=0$ when $k>n$.

Start with inclusion–exclusion: for finite sets $U,V$, $|U\cup V|=|U|+|V|-|U\cap V|$. Membership in both contributes twice to the sum, once to the union. For the event that *any* selected row records a particular family it is easier to count the complement: every selected index must lie outside $D_f$ for that family to be missed. For it to be shared, every index must lie inside $D_f$. Thus

$$
\Pr(T\cap D_f\ne\varnothing)=1-\frac{\binom{N-d_f}{k}}{\binom Nk},\qquad
\Pr(T\subseteq D_f)=\frac{\binom{d_f}{k}}{\binom Nk}.
$$

**Check the hypothesis.** For $N=3,d_f=1,k=2$, exactly one of the three pairs misses the family; none can share it. Multiplying two independent miss probabilities would instead give $(2/3)^2=4/9$, the wrong design. Penn State STAT 414, [Lesson 7, Definition 7.4](https://online.stat.psu.edu/stat414/Lesson07), gives the complete hypergeometric mass function; here the miss and all-present events are its endpoints.

## 2. Turn probabilities into expected counts

Use unit 1. Write $P(T)$ for pan **size** and $C(T)$ for core **size**. For each selected set, each count is the sum over $f\in F$ of its corresponding zero-or-one event indicator. Interchange the two finite sums (over subsets and over labels):

$$
\mathbb E P(T)=\sum_{f\in F}\left(1-\frac{\binom{N-d_f}{k}}{\binom Nk}\right),\qquad
\mathbb E C(T)=\sum_{f\in F}\frac{\binom{d_f}{k}}{\binom Nk}.
$$

This is **sample-based incidence rarefaction**: average over whole rows of a fixed table, not over counts within a row. No independence between families is needed. Even if two columns are identical their two indicators add twice. Dependence would matter for the variance of the sum; its mean alone is not an uncertainty interval. The pan formula is Colwell et al. (2012), [sample-based interpolation, Eq. (17)](https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf), applied to anonymous families. The all-present expression follows by all-success counting, not by treating that paper as a proof about cores. Read the [Atlas finite-average result](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/expect-pan-core.md).

**What is the next row worth?** Suppose $k<N$ and the next row is uniform among the $N-k$ remaining indices, conditional on the actual $T$. A label not yet in the pan still has all $d_f$ positive rows available: its chance of entering is $d_f/(N-k)$. A label still in the core has all $N-d_f$ negative rows available: its chance of leaving is $(N-d_f)/(N-k)$. Sum over the respective labels for the expected gain and loss. For the observed pair AB in the bridge below, only C remains: x enters for certain and no core label leaves. This conditional calculation uses the rest of the *known table*. It is not a discovery probability for a new pond.

**Boundary exercise.** A never-recorded label contributes zero to both counts for positive $k$; a label in every row contributes one to both. At $k=N$ the only subset is the whole table, so the pan counts $d_f>0$ and the core counts $d_f=N$. An additional row *outside* those $N$ is not another value of this finite curve.

## 3. Capstone: average the bridge, then break uniformity

Use units 1–2 on the same invented environmental records: $A=\{u,v\}$, $B=\{v,w\}$ and $C=\{v,x\}$. For $k=2$, the equally likely pairs AB, AC and BC all have pan size three and core size one. Independently, the frequencies of u, v, w, x are $1,3,1,1$. Each singleton contributes $2/3$ to expected pan and zero to expected core; v contributes one to both. Thus expected pan is $3(2/3)+1=3$; expected core is $1$. These constants conceal bias: changing the probabilities of **these three pairs** would leave both means unchanged.

**Remove only uniformity.** Keep $N=3,k=2$, but use $A'=\{u\}$, $B'=\{u,v\}$, $C'=\{w,x,y\}$. The unordered pair outcomes $(P,C)$ are $(2,1),(4,0),(5,0)$ for AB, AC, BC, respectively. The uniform expectations are $(11/3,1/3)$. Give those pairs probabilities $1/2,1/4,1/4$, still selecting two distinct indices. The means become $(13/4,1/2)$. Already for u, $d_u=2$ yet its probability of belonging to the core is $1/2$, not $1/3$; w is in the pan with probability $1/2$, not $2/3$. Under a known unequal design, sum the **probability masses** of favorable subsets rather than dividing their number by $\binom Nk$. The discrepancy is a selection effect with the table held fixed.

## 4. Perturb an observation without changing the design

Return to the uniform design of unit 2. In the original bridge, change only the C,u observation from zero to one. Which pairs now gain u in their union? Only BC. Which gain it in their intersection? Only AC. Each has probability $1/3$, so the new expectations are $10/3$ and $4/3$. In contrast, the recorded prevalence of u changes from $1/3$ to $2/3$. Derive the [single-entry sensitivity formula](single-entry-sensitivity.md) by fixing the changed row and counting its $k-1$ companions. The calculation gives the impact **if** that entry was wrong, not the probability of error.

**Inference exercise.** With no false positives, let a random target unit have latent presence probability $p$, and conditional detection probability $s$ when present. Then its recorded-positive probability is $ps$ by conditioning. Both $(p,s)=(1/2,1)$ and $(1,1/2)$ give $1/2$. Counts of positives alone cannot distinguish those explanations. With imperfect detection, the fixed-table equations still hold for the *recorded* indicators; substituting latent truth changes the estimand. See MacKenzie et al. (2002), [occupancy and detection model, pp. 2249–2250](https://www.sfu.ca/~lmgonigl/materials-qm/papers/mackenzie-2002-2248.pdf).

## 5. Predicting outside the frame is a different question

Combine units 3–4. Two extensions of A, B, C agree on every observed entry. A fourth row equal to A leaves pan size four and core size one. A fourth row consisting only of a previously unrecorded label z gives pan size five and core size zero (allow z in both worlds' common catalog as an all-zero observed column). No function of the first three rows determines which extension occurs.

A possible predictive model fixes a target catalog and assumes independent, identically distributed future rows from a specified target population, with a stable recording mechanism and marginal recorded-positive probabilities $q_f$. Conditional on the fixed observed rows and these model parameters, the expected number of **new recorded** labels in one independent future row is the sum of $q_f$ over labels missing from the observed pan. This is linearity of expectation, not an estimate of $q_f$ for unseen labels. A larger or unknown catalog also needs a model or bounds for unobserved labels. A convenience frame, changing detection or an omitted environmental stratum undermines transport to the target population. See Colwell et al., [sample-based incidence data, interpolation Eq. (17) versus extrapolation beyond the incidence reference sample](https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf).

**Frontier: empirical model adequacy, not an open counting theorem.** Does a proposed future-row model predict new *recorded* richness in a different environmental stratum? Colwell et al. (2012) distinguish interpolation and extrapolation. Specify the target frame and a prediction interval before examining held-out, already-aggregated site-visits; compare predicted and observed additions by stratum and assess detection comparability. A good check supports transport there, not universal coverage. The uniform finite-table identities require none of this evidence.

## Curriculum anchors

Harvard's [BIG PhD track, Overview](https://dbmi.hms.harvard.edu/education/phd-program/big-phd-track), places genetics alongside statistical analysis. MIT's [6.041/6.431 syllabus, General Information and Text](https://ocw.mit.edu/courses/6-041-probabilistic-systems-analysis-and-applied-probability-fall-2010/pages/syllabus/) motivates the probability prerequisite and stronger graduate derivations. Neither is a proof source for a microbial mechanism. Our population is a collection of observational units, not a model of inheritance, resistance or transmission.
