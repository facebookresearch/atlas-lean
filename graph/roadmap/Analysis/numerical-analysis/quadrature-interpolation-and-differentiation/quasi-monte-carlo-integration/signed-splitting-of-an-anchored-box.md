# Signed splitting of an anchored box

Let $z=(z^{(1)},\ldots,z^{(d)})\in[0,1]^d$. For each $i=1,\ldots,d$ let $m_i\ge0$ be an integer and let $z_0^{(i)}=0,z_1^{(i)},\ldots,z_{m_i}^{(i)},z_{m_i+1}^{(i)}=z^{(i)}$ be numbers in $[0,1]$, in any order. For $j=(j_1,\ldots,j_d)$ with $0\le j_i\le m_i$ put

$$
I(j)=\prod_{i=1}^d\bigl[\min(z_{j_i}^{(i)},z_{j_i+1}^{(i)}),\,\max(z_{j_i}^{(i)},z_{j_i+1}^{(i)})\bigr),\qquad
\epsilon(j)=\prod_{i=1}^d\operatorname{sgn}\bigl(z_{j_i+1}^{(i)}-z_{j_i}^{(i)}\bigr),
$$

with $\operatorname{sgn}0=0$. Then every real function $\nu$ that is finitely additive on the finite unions of half-open boxes in $[0,1)^d$ satisfies

$$
\nu\bigl([0,z)\bigr)=\sum_j\epsilon(j)\,\nu\bigl(I(j)\bigr),\qquad[0,z)=\prod_{i=1}^d[0,z^{(i)}).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §2, Definition 1 and Lemma 2, p. 3.
