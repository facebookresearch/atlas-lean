# Bloch–Kato Tamagawa measure and local Tamagawa factors

For a critical pure motive $M$ over $\mathbb{Q}$ of weight $w \le -1$ with a fixed de Rham volume form $\omega$, Bloch and Kato construct local Haar measures on $A(\mathbb{R})$ and $H^1_f(\mathbb{Q}_p, T_p)$ via the period isomorphism and $\exp_{V_p}$, whose global quotient volume defines $\operatorname{Tam}(M)$.

**Definition (Bloch–Kato Tamagawa measure and Tamagawa number).** Let $M$ be a critical pure motive over $\mathbb{Q}$ of weight $w \le -1$ (so $I^+(M) \colon H_B(M)^+ \otimes \mathbb{R} \xrightarrow{\sim} t_M \otimes \mathbb{R}$ is an isomorphism, where $t_M = H_{\mathrm{dR}}(M)/\operatorname{Fil}^0 H_{\mathrm{dR}}(M)$), with Betti lattice $T_B \subset H_B(M)$, compatible $G_{\mathbb{Q}}$-stable lattices $T_\ell \subset V_\ell(M) = T_B \otimes_{\mathbb{Z}} \mathbb{Q}_\ell$, and torsion quotient $A = \bigoplus_\ell V_\ell(M)/T_\ell$. Assume $H^1_f(\mathbb{Q}, V_\ell) = 0$ and $V_\ell^{G_{\mathbb{Q}}} = 0$ (so the global point group $A(\mathbb{Q}) := H^1_f(\mathbb{Q}, T)$ is finite and identifies with $H^0(\mathbb{Q}, A)$), and fix a nonzero $\mathbb{Q}$-basis $\omega \in \det_{\mathbb{Q}}(t_M)^\vee$.

1. **Archimedean measure $\mu_{\infty, \omega}$:** Since $I^+(M)$ is an isomorphism, $T_B^+$ maps onto a full lattice in $t_M \otimes_{\mathbb{Q}} \mathbb{R}$, so the quotient $A(\mathbb{R}) := \bigl(t_M \otimes_{\mathbb{Q}} \mathbb{R}\bigr) / \operatorname{im}(T_B^+)$ is a compact real Lie group endowed with the Haar measure $\mu_{\infty, \omega}$ induced by $\omega$.
2. **$p$-adic measure $\mu_{p, \omega}$ and local Tamagawa factor:** For each prime $p$, $\omega$ induces a Haar measure on $t_M \otimes \mathbb{Q}_p$, transported via $\exp_{V_p}$ to a Haar measure $\mu_{p, \omega}$ on $H^1_f(\mathbb{Q}_p, T_p)$. At every good crystalline prime $p$ (where $T_p$ comes from a smooth proper model over $\mathbb{Z}_p$, $p$ is sufficiently large relative to the Hodge–Tate weights, and $\omega$ is a $\mathbb{Z}_p$-basis of the integral lattice), Bloch–Kato (§4.1) yields $\mu_{p, \omega}(H^1_f(\mathbb{Q}_p, T_p)) = P_p(M, 1) = L_p(M, 0)^{-1}$, where $P_p(M, u) = \det(1 - \operatorname{Frob}_p^{-1} u \mid V_\ell(M)^{I_p})$ ($\ell \ne p$). The **local Tamagawa factor** is therefore

$$
\operatorname{Tam}_{p, \omega}(T_p) := \mu_{p, \omega}\bigl(H^1_f(\mathbb{Q}_p, T_p)\bigr) \cdot P_p(M, 1)^{-1} \in \mathbb{Q}_{> 0},
$$

which equals $1$ at all good crystalline primes (hence for all but finitely many primes $p$).
3. **Global Tamagawa number:** When $P_p(M, 1) \ne 0$ for all $p$ and $L(M, 0) \ne 0$, endowing the product $\mathcal{A}(M) := A(\mathbb{R}) \times \prod_p H^1_f(\mathbb{Q}_p, T_p)$ with the measure $L(M, 0)^{-1} \mu_{\infty, \omega} \prod_p (\mu_{p, \omega} P_p(M, 1)^{-1})$ and taking the volume of the quotient $\mathcal{A}(M) / A(\mathbb{Q})$ defines the **global Tamagawa number**

$$
\operatorname{Tam}(M) := \frac{L(M, 0)^{-1} \cdot \mu_{\infty, \omega}\bigl(A(\mathbb{R})\bigr) \cdot \prod_{p} \operatorname{Tam}_{p, \omega}(T_p)}{\# H^0(\mathbb{Q}, A)},
$$

which converges and is independent of $\omega \in \det_{\mathbb{Q}}(t_M)^\vee \setminus \{0\}$ by the product formula $\prod_{v \le \infty} |c|_v = 1$ for $c \in \mathbb{Q}^\times$.

## Depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Global Bloch–Kato Selmer group](global-bloch-kato-selmer-group.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)

## Proof depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Global Bloch–Kato Selmer group](global-bloch-kato-selmer-group.md)

## Sources

- Spencer Bloch and Kazuya Kato, *$L$-functions and Tamagawa numbers of motives*, in *The Grothendieck Festschrift*, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990, §4.1 and §5.9–§5.14, pp. 363–385, <https://doi.org/10.1007/978-0-8176-4574-8_9>.
- Jean-Marc Fontaine and Bernadette Perrin-Riou, *Autour des conjectures de Bloch et Kato: cohomologie galoisienne et valeurs de fonctions $L$*, in *Motives*, Proceedings of Symposia in Pure Mathematics 55, Part 1, American Mathematical Society, 1994, §III.4, <https://doi.org/10.1090/pspum/055.1/1265546>.
