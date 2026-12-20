# Biased sampling of the two preimages of a point

Doubling forgets the first binary digit. Choosing which preimage to take puts a digit back, but need not put it back with equal probability. Fix the cut at $0$ on the circle $X=\mathbb R/\mathbb Z$, use representatives in $[0,1)$, and write $T(x)=\{2x\}$. The parameter $0<p<1$ is the probability of prepending **one**; put $q=1-p$. Entropies are in nats.

## Expansion

1. For $i=0,1$ use the Borel section $u_i(x)=(i+x)/2$. The sampling operator on Borel probabilities is $K\eta=q(u_0)_*\eta+p(u_1)_*\eta$. Then $T_*K\eta=\eta$. The sections use the chosen cut; continuity of the individual sections on the circle is not required.
2. A word $w$ of $d$ bits, interpreted as an integer $a$ with leading zeros allowed, specifies $C_w=[a/2^d,(a+1)/2^d)$. If it has $j$ ones, $(K^n\eta)(C_w)=p^j q^{d-j}$ for **every** starting law and $n\ge d$: the last $d$ choices, read backwards, supply the leading bits. In particular an atom started at the cut still uses the cell on the right.
3. Evaluate independent bits of bias $p$ by $\sum_{i\ge1} b_i2^{-i}$ modulo one. Almost surely the bits are not eventually one, so these are the reduced digits (a dyadic rational takes its terminating name). The image law $\nu_p$ has the masses in (2); they are positive and bounded by $\max(p,q)^d$, giving full support and no atoms. Prepending an independent bit fixes this law. For any continuous real circle test $g$, matching masses on the depth-$n$ mesh bounds $|\int g\,dK^n\eta-\int g\,d\nu_p|$ by the modulus of continuity of $g$ at $2^{-n}$. Thus $\nu_p$ attracts every starting law weakly and is the only $K$-fixed probability. It is $T$-invariant, but so is $\delta_0$.
4. Reduced digits invert evaluation on the conull set of names not eventually one and turn $T$ into the one-sided shift. In particular $\nu_p(C_w\cap T^{-d}A)=p^jq^{d-j}\nu_p(A)$ for Borel $A$. The interval law is mixing and has entropy $-p\ln p-q\ln q$ by this measured coding; a raw series with an eventually-one tail need not give the reduced name.
5. Apply the product-coordinate frequency law to the bit itself: reduced names have limiting proportion $p$ of ones, $\nu_p$-almost surely. Distinct biases therefore give mutually singular interval laws. At $p=1/2$ the cell weights are lengths, hence every other bias is singular to length. Nevertheless almost every orbit is dense for each bias: apply the ergodic theorem to the indicators of the countably many dyadic cells, each of positive mass.
6. For multiplication by an integer $m\ge2$ on the same circle, the half-open $m$-adic partition generates by forward observations. For any invariant probability its entropy rate is the infimum of the length-$n$ block entropies divided by $n$, each at most $\ln m$. Equality requires **every** block distribution to be uniform on its $m^n$ cells. Only normalised length has those masses, and it attains the bound. Thus length is the unique maximising law among all invariant laws, not just among independent digit laws; the compact circle map has topological entropy $\ln m$ by the variational principle.

## Depends on

- [Mixing of a measured system](../../ergodic-theory/mixing/is-mixing.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)
- [Topological entropy on a compact space](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)

## Proof depends on

- [Empirical means of product coordinates](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Pointwise ergodic theorem](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Mixing of the one-sided product shift](../../ergodic-theory/mixing/is-mixing-shift.md)
- [Finite Bernoulli entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)
- [Entropy under measured isomorphism](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [The forward generator theorem](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), E.6.34 A–B, pp. 55–56, 58–60 (sampling and limiting law); E.10.56, pp. 103–104 (integer multiplication and maximal entropy).
- For integer-base evaluation and reconstruction, [Mathlib, `Real.ofDigits_digits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/OfDigits.lean).
