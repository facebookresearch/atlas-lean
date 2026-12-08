# Dress’s $p$-local Burnside idempotents

Let $G$ be a finite group, $p$ a prime, and $A(G)_{(p)}=A(G)\otimes_{\mathbb Z}\mathbb Z_{(p)}$,
where the denominators in $\mathbb Z_{(p)}$ are prime to $p$. For each
$G$-conjugacy class of $p$-perfect subgroups $L\leq G$, there is a unique
idempotent $\epsilon_L^G\in A(G)_{(p)}$ with marks

$$
\phi_H(\epsilon_L^G)=
\begin{cases}
1 & \text{if } O^p(H) \text{ is conjugate to } L \text{ in }G,\\
0 & \text{otherwise},
\end{cases}
\qquad (H\leq G).
$$

These are exactly the nonzero primitive idempotents. Under rationalization,
$\epsilon_L^G$ is the sum of the rational primitive idempotents $e_H^G$
over the conjugacy classes $[H]$ satisfying $[O^p(H)]=[L]$.

## Proof sketch

The localized mark map is injective, since the integral one is injective and
localization is exact. Idempotent marks are $0$ or $1$.
The $p$-group $H/O^p(H)$ acts on $X^{O^p(H)}$ for each finite $G$-set $X$.
Its fixed points are $X^H$, and every other orbit has size divisible by $p$.
Thus $\phi_H\equiv\phi_{O^p(H)}$ modulo $p$ on $A(G)_{(p)}$, so the two
marks agree on idempotents.

For existence, let $f$ be the indicator of one residual class. At $H$,
choose a Sylow $p$-subgroup $P_H$ of $W_GH=N_G(H)/H$. For each $w\in P_H$
let $K_w$ be the inverse image of $\langle w\rangle$ in $N_G(H)$. The
$p$-group $K_w/H$ acts on $X^H$ with fixed points $X^{K_w}$, so the two
marks agree modulo $p$ on every finite $G$-set and hence have the same
kernel after reduction modulo $p$ on $A(G)$. Dress's Proposition 1(d)
then gives $G$-conjugate residuals. Subgroup monotonicity gives
$O^p(H)\leq O^p(K_w)$; conjugacy gives equal finite orders, so
$O^p(K_w)=O^p(H)$. Consequently

$$
\sum_{w\in P_H} f([K_w])=|P_H|\,f([H]).
$$

Any localized orbit mark vector also has its sum over $P_H$ in
$|P_H|\mathbb Z_{(p)}$: before localization this sum counts pairs consisting
of a point of $(G/J)^H$ and an element of its stabilizer in $P_H$, for the
orbit $G/J$. Now subtract localized orbit marks in descending subgroup
order. Once the residual tuple is zero at all larger subgroups, only the
identity in $P_H$ contributes to its sum at $H$. Its value at $H$ is thus
in $|P_H|\mathbb Z_{(p)}=|W_GH|\mathbb Z_{(p)}$. Subtract that value divided
by $|W_GH|$ times the mark vector of $[G/H]$; larger classes and other
classes of the same order remain zero by the orbit mark formula. This
constructs the required element. The indicators of the nonempty fibers are
orthogonal, and every idempotent is a sum of them. Hence each one is
primitive, and rationally the displayed mark tuple is the sum of its
individual coordinate indicators.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [The largest $p$-perfect subgroup](p-residual-largest-p-perfect-subgroup.md)
- [Rational primitive idempotents of a Burnside ring](rational-burnside-primitive-idempotents.md)

## Proof depends on

- [The mark lattice and its index](finite-group-mark-lattice-index.md)
- [Existence of Sylow subgroups](../../../sylow-and-hall-subgroups/sylow-existence.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)

## Sources

- Andreas Dress, *A Characterisation of Solvable Groups*, Math. Z. 110 (1969), 213–217 — [published scan](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN266833020_0110/LOG_0032.pdf), diagonal marks (6)–(7), Proposition 1(d), p. 215, for equality of mod-$p$ mark kernels if and only if the $p$-residuals are conjugate; its orbit congruence for normal $p$-extensions, p. 216; and the prime-set generalization following Proposition 2, pp. 216–217.
- Benjamin Böhme, *Multiplicativity of the idempotent splittings of the Burnside ring and the G-sphere spectrum*, Adv. Math. 347 (2019), 904–939 — [author version](https://arxiv.org/abs/1802.01938v3), §3.1, especially Theorem 3.4, and Lemma 4.12(a) for subgroup monotonicity of the residual.
