# Elementary integrability with absolute value is undecidable

Once the absolute value may be used, no algorithm decides whether an explicit function of one real variable built from sine expressions, absolute values and the factor $\exp(x^2)$ has an elementary antiderivative on the whole real line, in contrast with Risch's algorithm for elementary towers.

**Theorem (Richardson; π-free form by Laczkovich).** Let $\sigma(x) = \tfrac12 (|x| - |x - 1| + 1)$, which is $0$ for $x \le 0$, $x$ for $0 < x < 1$ and $1$ for $x \ge 1$, and let $F_a$ be the computable family of one-variable sine expressions, in the class $\mathscr S$ built from the integers and $x$ by addition, multiplication and composition with $\sin$, for which it is undecidable whether $F_a > 1$ everywhere or $F_a$ takes values below $-1$ and above $1$. Then it is impossible to decide, given $a \in \mathbb Z$, whether

$$
\int \sigma(-F_a(x))\, e^{x^2} \, dx
$$

is an elementary function on all of $\mathbb R$.

## Depends on


- [Nonnegativity, positivity and zeros of one-variable sine expressions are undecidable](sign-and-zeros-of-one-variable-sine-terms.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Nonnegativity, positivity and zeros of one-variable sine expressions are undecidable](sign-and-zeros-of-one-variable-sine-terms.md)
- [Absolute-value formula for the clamp to the unit interval](absolute-value-clipped-ramp.md): the function $\sigma$ of the theorem is the clamp to $[0,1]$.
- [Clipping the two sign cases of sine expressions](clipping-sine-sign-cases.md)
- [Elementary meromorphic functions](elementary-meromorphic-function.md)

## Expansion

In the everywhere-greater-than-$1$ case, clipping makes the integrand zero on all of $\mathbb R$, so the constant zero function is an elementary antiderivative. In the other case, continuity at a point with $F_a(x)<-1$ gives a nonempty open interval on which $F_a<-1$. The clipped factor equals $1$ there, so any global antiderivative restricts to an antiderivative of $e^{x^2}$ on that interval.

The remaining analytic step is to justify Liouville’s obstruction: $e^{z^2}$ has no elementary antiderivative on a nonempty connected complex open set in the meromorphic tower sense. To apply it on the real interval, justify that a candidate elementary formula allowing absolute values gives an ordinary elementary meromorphic germ after restricting to a smaller nonempty interval. Once the second branch is excluded, a decider for elementary integrability would distinguish the two sign cases by applying it to the integrand computed from the input integer $a$.

## Sources

- Daniel Richardson, "Some undecidable problems involving elementary functions of a real variable", *Journal of Symbolic Logic* 33(4), 1968, pp. 514–520, <https://doi.org/10.2307/2271358>: Section 2, Theorem Three (cited after the survey below).
- B. Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; read as arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>: Remark 9.5 in Section 9.3 ("Integration") of that version, with the functions $F_a$ recorded at the end of Section 9.1.3.
