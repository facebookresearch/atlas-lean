# The characteristic function of a finitary argumentation framework is continuous

Let $\mathrm{AF}$ be a *finitary* [argumentation framework](abstract-argumentation-framework.md), that is, one in which each argument is attacked by only finitely many arguments. Then its [characteristic function](characteristic-function-of-an-argumentation-framework.md) $F_{\mathrm{AF}}$ is $\omega$-continuous: for every increasing sequence $S_0 \subseteq S_1 \subseteq \cdots$ of sets of arguments, $F_{\mathrm{AF}}\bigl(\bigcup_n S_n\bigr) = \bigcup_n F_{\mathrm{AF}}(S_n)$.

## Proof

Monotonicity gives the inclusion $\supseteq$. If $A \in F_{\mathrm{AF}}(S)$ for $S = \bigcup_n S_n$, then $A$ has only finitely many attackers, each attacked by a member of $S$, hence by a member of some $S_n$; the sequence is increasing, so there is one $m$ with $A \in F_{\mathrm{AF}}(S_m)$.

## Remarks

The source's claims beyond the statement above. On the hypothesis: "In general, FAF is not continuous, but if the argumentation framework is finitary then it is." (Section 2.2, before Definition 27.) "An example of a non-finitary argumentation framework is given in Appendix A." (Section 2.2, after Lemma 28.)

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [The characteristic function of an argumentation framework is monotone](characteristic-function-of-an-argumentation-framework.md)

## Proof depends on

- [The characteristic function of an argumentation framework is monotone](characteristic-function-of-an-argumentation-framework.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.2: Definition 27 (finitary frameworks) and Lemma 28 with its proof.
