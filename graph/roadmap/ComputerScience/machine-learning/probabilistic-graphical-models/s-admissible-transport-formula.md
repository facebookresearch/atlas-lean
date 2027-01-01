# Transport formula for S-admissible pretreatment covariates

Let $D$ be a selection diagram for a source population $\Pi$ and a target population
$\Pi^*$, with selection variables $S$. Write $P$ and $P^*$ for probabilities in the
source and target respectively. Let $X,Y,Z$ be pairwise disjoint sets of observed
variables. Suppose that

- $Z$ consists of pretreatment covariates: no member of $Z$ is a descendant of any member of $X$;
- $Z$ is S-admissible for the effect of $X$ on $Y$: after deleting arrows into $X$, the set $X\cup Z$ d-separates $Y$ from $S$.

Fix a treatment setting $x$. Assume that the common causal model of $D$ is a finite Markovian
model on a directed acyclic graph: every variable takes finitely many values, every latent common
cause is an explicit node, the remaining noises of the nodes are mutually independent, and the
selection variables are roots, independent of each other and of the noises, which take both of
their settings with positive probability. Then in particular $Y$ and $Z$
are finite-valued and the probabilities of individual outcomes $y$ determine the law of $Y$.
Call a pair of populations inducing $D$ *supported* if every assignment $z$ with $P^*(z)>0$ has $P(z\mid\mathrm{do}(x))>0$,
and assume that the source experiments give the conditional law of $Y$ under
$\mathrm{do}(x)$ given $Z=z$ for each such $z$. Then the effect of $\mathrm{do}(x)$ on $Y$
in the target is transportable from $\Pi$ to $\Pi^*$ in $D$ within the supported pairs:
any two supported pairs inducing $D$ that agree on the data $(P,P^*,I)$ agree on it.
For every supported pair and every outcome $y$ it is given by

$$
P^*(y\mid\mathrm{do}(x)) =
\sum_{z:\,P^*(z)>0} P(y\mid\mathrm{do}(x),z)\,P^*(z).
$$

The weights are observational probabilities in the target. A stratum of zero target
mass needs no conditional probability. If $Z$ is empty, the sum has one term, with
weight one.

Pearl and Bareinboim write the formula with sums over $z$ without fixing the value sets of
the variables. This page states the finite-valued case only; the countable and continuous
cases are not stated here.

## Depends on

- [Selection diagrams for two populations](selection-diagrams.md)
- [Transportability of a causal effect](transportability-of-a-causal-effect.md)
- [S-admissibility for a causal effect](s-admissibility.md)
- [Intervention on a set of nodes in a structural causal model with node-wise noise](structural-causal-models-and-counterfactuals/do-set-2.md)
- [Descendant relation in a Bayesian network](causal-bayesian-networks/is-descendant.md)
- [d-separation](causal-bayesian-networks/dseparated.md)

## Proof depends on

- [Rule 1 of the do-calculus](causal-bayesian-networks/do-calculus-rule1.md) (deletion of observations).
- [Rule 3 of the do-calculus](causal-bayesian-networks/do-calculus-rule3.md) (deletion of actions; with no other action and no conditioning it gives $P^*(z\mid\mathrm{do}(x))=P^*(z)$ for the set intervention, since $Z$ contains no descendant of $X$).
- [Splitting a sum by the values on a set of nodes](causal-bayesian-networks/sum-filter-mul-eq-sum-marginal.md) (the law of total probability over the finitely many strata of $Z$).

The rules are used for causal diagrams as in §2.5 of Pearl and Bareinboim (2014);
the linked statements are the finite Bayesian network versions. They apply here because, under
the assumptions above, the joint law of all variables, latent and selection variables included,
factorizes along the graph, and so do the interventional laws. Finite value sets alone are not
enough: two equal fair bits at distinct roots do not factorize.

## Sources

- J. Pearl and E. Bareinboim, [*External Validity: From Do-Calculus to Transportability Across Populations*](https://arxiv.org/pdf/1503.01603v1), Statistical Science 2014, electronic reprint, §2.5, equations (2.5) and (2.7) (the two rules for causal diagrams), equation (3.1) and §5, Theorem 2, Definition 8, Corollary 1 and Example 7 (conditioning on $X\cup Z$, weighting and empty covariates). The support condition makes explicit where the conditional in (3.1) must be defined.
- J. Pearl and E. Bareinboim, [*Transportability of Causal and Statistical Relations: A Formal Approach*](https://cdn.aaai.org/ojs/7861/7861-13-11389-1-2-20201228.pdf), AAAI 2011, pp. 248–251, Theorem 1 (reduction criterion), Theorem 2 and Corollary 1, equations (1) and (6) (weighting and its proof, with Definition 4's earlier test).
- J. Pearl and E. Bareinboim, [*Transportability across studies: A formal approach*](https://ftp.cs.ucla.edu/pub/stat_ser/r372.pdf), technical report R-372, August 2018 revision, §4, Theorem 1, Definition 4 and Corollary 1, equations (7)–(10) (report version of the earlier test and weighting).
- J. Pearl, [*The Do-Calculus Revisited*](https://arxiv.org/pdf/1210.4852), UAI 2012 keynote, §3, Theorem 1 (sufficient reduction criterion) and equation (7) (the age example).
