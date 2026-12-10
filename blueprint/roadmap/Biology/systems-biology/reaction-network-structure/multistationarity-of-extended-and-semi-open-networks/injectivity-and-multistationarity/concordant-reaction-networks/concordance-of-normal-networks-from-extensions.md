# Concordance of normal networks from extensions

This page relates the concordance of a normal reaction network to the concordance of its fully open extension, the network obtained by adding a degradation reaction $s \to 0$ for every species $s$.

**Setting.** Reaction networks and concordance are as in the injectivity characterization listed under Depends on. A network has species $\mathscr{S}$, complexes $\mathscr{C} \subset \mathbb{R}^{\mathscr{S}}_{\ge 0}$ and reactions $y \to y'$ in $\mathscr{R}$, where $\operatorname{supp} y$ is the set of species $s$ with $y_s > 0$; its stoichiometric subspace $S$ is the span of the reaction vectors $y' - y$. With $L\alpha = \sum_{y\to y'} \alpha_{y\to y'}(y' - y)$ for $\alpha \in \mathbb{R}^{\mathscr{R}}$, a network is *concordant* if there are no $\alpha \in \ker L$ and nonzero $\sigma \in S$ such that, for every reaction $y \to y'$, either $\alpha_{y\to y'} \neq 0$ and some $s \in \operatorname{supp} y$ has $\sigma_s$ of the sign of $\alpha_{y\to y'}$, or $\alpha_{y\to y'} = 0$ and the numbers $\sigma_s$, $s \in \operatorname{supp} y$, are all zero or include two of opposite sign. A network is *normal* if there are $q \in \mathbb{R}^{\mathscr{S}}_{>0}$ and $\eta \in \mathbb{R}^{\mathscr{R}}_{>0}$ such that $\sigma \mapsto \sum_{y\to y'} \eta_{y\to y'}\big(\sum_s q_s y_s \sigma_s\big)(y'-y)$ is nonsingular on $S$. Each species $s$ is identified with the complex whose entry is $1$ at $s$ and $0$ elsewhere, and $0$ denotes the zero complex. The *fully open extension* of the network has the same species $\mathscr{S}$, the complexes $\mathscr{C} \cup \mathscr{S} \cup \{0\}$ and the reactions $\mathscr{R} \cup \{s \to 0 : s \in \mathscr{S}\}$, so a degradation reaction already in $\mathscr{R}$ is not added again. Its concordance is concordance as above, taken with these reactions, their map $L$ and their stoichiometric subspace.

**Theorem.** A normal network is concordant whenever its fully open extension is concordant.

## Depends on

- [Concordance characterizes injectivity under all weakly monotonic kinetics](concordance-characterizes-injectivity-under-weakly-monotonic-kinetics.md)

## Proof depends on

None.

## Sources

- Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks", Mathematical Biosciences 240 (2012), 92–113, <https://doi.org/10.1016/j.mbs.2012.05.004>; numbering as in arXiv:1109.2923: Theorem 7.6 (Section 7).
