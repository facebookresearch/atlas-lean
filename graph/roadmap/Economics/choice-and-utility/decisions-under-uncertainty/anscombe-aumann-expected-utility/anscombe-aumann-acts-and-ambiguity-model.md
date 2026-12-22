# Anscombe–Aumann acts and the ambiguity model

The Anscombe–Aumann framework models uncertainty by acts that map states of the world to objective lotteries, so that acts can be mixed state by state.

**Setting.** Let $S$ be a nonempty set of states, $\Sigma$ an algebra of subsets of $S$, and $X$ a nonempty set of prizes. Let $\Delta(X)$ be the set of *simple lotteries* on $X$: functions $p\colon X \to [0,1]$ with finite support and $\sum_{x \in X} p(x) = 1$, mixed pointwise. An *act* is a function $f\colon S \to \Delta(X)$ that takes finitely many values and satisfies $f^{-1}(p) \in \Sigma$ for every $p \in \Delta(X)$; $\mathcal{F}$ is the set of acts. For $f, g \in \mathcal{F}$ and $\alpha \in [0,1]$ the *mixture* $\alpha f + (1-\alpha) g$ is the act $s \mapsto \alpha f(s) + (1-\alpha) g(s)$. Each $p \in \Delta(X)$ is identified with the constant act $s \mapsto p$. A preference is a binary relation $\succsim$ on $\mathcal{F}$ with asymmetric part $\succ$ and symmetric part $\sim$.

**Definition (basic axioms).** A preference $\succsim$ on $\mathcal{F}$ satisfies:

- *weak order* if it is complete and transitive;
- *monotonicity* if $f(s) \succsim g(s)$ for every $s \in S$ (comparing constant acts) implies $f \succsim g$;
- *Archimedean continuity* if $f \succ g \succ h$ implies that there are $\alpha, \beta \in (0,1)$ with $\alpha f + (1-\alpha) h \succ g \succ \beta f + (1-\beta) h$;
- *nondegeneracy* if $f \succ g$ for some $f, g \in \mathcal{F}$;
- *uncertainty aversion* if $f \sim g$ and $\alpha \in (0,1)$ imply $\alpha f + (1-\alpha) g \succsim f$.

**Definition (finitely additive probabilities and integrals).** Let $\Delta(\Sigma)$ be the set of finitely additive probabilities on $\Sigma$, i.e. functions $P\colon \Sigma \to [0,1]$ with $P(S) = 1$ and $P(A \cup B) = P(A) + P(B)$ for disjoint $A, B \in \Sigma$. Let $B_0(\Sigma)$ be the space of simple $\Sigma$-measurable functions $\varphi\colon S \to \mathbb{R}$ (finite range, every level set in $\Sigma$), and set $\int \varphi\,dP = \sum_{c \in \varphi(S)} c\,P(\{s : \varphi(s) = c\})$. The *weak\* topology* on $\Delta(\Sigma)$ is the coarsest topology making $P \mapsto \int \varphi\,dP$ continuous for every $\varphi \in B_0(\Sigma)$; in it $\Delta(\Sigma)$ is a compact convex set.

**Definition (affine utility on lotteries).** A function $U\colon \Delta(X) \to \mathbb{R}$ is *affine* if $U(\alpha p + (1-\alpha) q) = \alpha U(p) + (1-\alpha) U(q)$ for all $p, q \in \Delta(X)$ and $\alpha \in [0,1]$; equivalently $U(p) = \sum_{x \in X} p(x)\,u(x)$, where $u(x)$ is the value of $U$ at the degenerate lottery on $x$. For every act $f$ the composite $U \circ f$ belongs to $B_0(\Sigma)$.

## Depends on

- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Sources

- David Schmeidler, *Subjective Probability and Expected Utility without Additivity*, *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053), Section 2, pp. 574–577 (lotteries with finite support, the act space $L_0$ on an algebra, weak order, continuity, monotonicity, nondegeneracy, and affine utility on lotteries) (not read; unverified).
- Itzhak Gilboa and David Schmeidler, *Maxmin expected utility with non-unique prior*, *Journal of Mathematical Economics* 18(2):141–153, 1989, [doi:10.1016/0304-4068(89)90018-9](https://doi.org/10.1016/0304-4068(89)90018-9), Section 2, pp. 144–145 (axioms A.1–A.6, including uncertainty aversion, and compactness of the finitely additive probabilities in the weak\* topology) (not read; unverified).
- F. J. Anscombe and R. J. Aumann, *A Definition of Subjective Probability*, *The Annals of Mathematical Statistics* 34(1):199–205, 1963, [doi:10.1214/aoms/1177704255](https://doi.org/10.1214/aoms/1177704255), Section 2, p. 200 (roulette lotteries and horse lotteries) and Section 3, pp. 200–201 (horse lotteries whose prizes are roulette lotteries).
- Itzhak Gilboa and Massimo Marinacci, *Ambiguity and the Bayesian Paradigm*, survey, full version of April 2011 (an abridged version appears in D. Acemoglu, M. Arellano, and E. Dekel (eds.), *Advances in Economics and Econometrics: Tenth World Congress*, Vol. I, Cambridge University Press, 2013), [author's copy](https://itzhakgilboa.weebly.com/uploads/8/3/6/3/8363317/gilboa_marinacci_ambiguity_and_the_bayesian_paradigm_full_version.pdf), Section 3.1 (simple lotteries, simple $\Sigma$-measurable acts on an algebra, mixtures of acts, and axioms AA.1 weak order, AA.2 monotonicity, AA.4 Archimedean and AA.5 nondegeneracy) and Section 3.3 (the set of finitely additive probabilities and uncertainty aversion S.6).
