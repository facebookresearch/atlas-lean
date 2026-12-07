# Mixture of uniforms for partial exchangeability

This page concerns finite sets of discrete variables whose probability depends only on the value of a statistic. It asks how the joint distribution is built from the level sets of that statistic, and how much probability each level set carries.

**Definitions.** Let $X = (X_1, \dots, X_n)$ take values in finite sets $D_1 \times \dots \times D_n$, with joint distribution $\Pr$, and write $\Pr(x)$ for $\Pr(X = x)$. Let $T : D_1 \times \dots \times D_n \to \mathcal T$ be a map to a finite set. $X$ is *partially exchangeable with respect to $T$* if $T(x) = T(x')$ implies $\Pr(x) = \Pr(x')$. For a set $S$ of assignments, $\Pr(S)$ is the probability that $X \in S$, and $|S|$ is the number of assignments in $S$.

**Theorem.** If $X$ is partially exchangeable with respect to $T$, sum over the attained values of $T$. Let $S_t = T^{-1}(t)$ and let $U_t$ be the uniform distribution on $S_t$ for each $t$ with $S_t \ne \emptyset$. Then $\Pr = \sum_{t} \Pr(S_t)\, U_t$, and $\Pr(S_t) = |S_t| \Pr(x)$ for every $x \in S_t$.

**Proof.** Within a nonempty level set $S_t$, all assignments have the same probability. Adding those probabilities gives the mass of $S_t$; mixing the uniform distributions with these masses recovers the original probability of every assignment, including on sets of mass zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Niepert and G. Van den Broeck, "Tractability through exchangeability: a new perspective on efficient probabilistic inference", *Proceedings of the AAAI Conference on Artificial Intelligence* 28(1) (2014), [doi:10.1609/aaai.v28i1.9073](https://doi.org/10.1609/aaai.v28i1.9073); locators in [arXiv:1401.1247](https://arxiv.org/abs/1401.1247). §3, Theorem 1 and the paragraph following it (the mixture of uniform distributions and $\Pr(S_t) = \Pr(\mathbf x)\,|S_t|$).
- P. Diaconis and D. Freedman, "De Finetti's generalizations of exchangeability", in R. C. Jeffrey (ed.), *Studies in Inductive Logic and Probability*, Vol. II, University of California Press, 1980. The mixture-of-uniforms representation for partial exchangeability with respect to a statistic (credited for Theorem 1 of Niepert and Van den Broeck, cited as Diaconis and Freedman 1980a).
