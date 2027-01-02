# Ok–Masatlioglu relative discounting representation

Time preferences that may be intransitive are represented by comparing utilities through a relative discount function of the two dates; exponential and hyperbolic discounting are examples of transitive cases, while subadditive discounting and preference cycles are allowed.

**Setting.** Let $X$ be a nonempty open interval of monetary outcomes and $T=[0,\infty)$. A time preference is a complete, possibly intransitive relation $\succsim$ on $X\times T$.

**Theorem (Ok and Masatlioglu 2007, Theorem 1).** The relation $\succsim$ satisfies axioms A1–A6 of the paper, including outcome sensitivity, if and only if there are a strictly increasing homeomorphism $U:X\to(0,\infty)$ and a continuous $\eta:T\times T\to(0,\infty)$ with $\lim_{t\to\infty}\eta(s,t)=0$ for each $s$, such that

$$
(x,s)\succsim(y,t)\iff U(x)\ge\eta(s,t)\,U(y),
$$

where $\eta(s,s)=1$, $\eta(s,t)\eta(t,s)=1$, and $\eta(s,t)$ is strictly increasing in $s$ and strictly decreasing in $t$. Given $U$, the function $\eta$ is uniquely determined by $\succsim$.

**Conventions.** Exponential discounting is $\eta(s,t)=\delta^{t-s}$; $\succsim$ is transitive if and only if $\eta(r,s)\eta(s,t)=\eta(r,t)$, equivalently $\eta(s,t)=D(t)/D(s)$ for a discount function $D$.

## Expansion

- Use continuity and monotonicity to define, for each pair of dates, the outcome-equivalence map from date-$t$ outcomes to date-$s$ outcomes.
- Use the separability axioms to show these maps are multiplicative in a common utility scale $U$.
- Define $\eta(s,t)$ as the resulting ratio and derive its normalization, reciprocity and monotonicity from impatience.

## Depends on

- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

None.

## Sources

- [Ok and Masatlioglu (2007), A theory of (relative) discounting, Journal of Economic Theory 137](https://doi.org/10.1016/j.jet.2007.01.008)
