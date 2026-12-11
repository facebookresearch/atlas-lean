# Existence, uniqueness and mass conservation for the Colombo–Garavello–Lécureux-Mercier crowd model

Colombo, Garavello and Lécureux-Mercier prove that their nonlocal crowd model has, for every integrable BV initial density with values in $[0, R]$, a unique weak entropy solution for all times, with values in $[0, R]$ and with the total mass of pedestrians conserved.

Let $N \ge 1$ and $V, R > 0$, and let $v$, $\nu$ and the weak entropy solutions be as on the page of the Colombo–Garavello–Lécureux-Mercier model, now with a general nonlocal operator $\mathcal{I}$ in place of the deviation built from $\eta$. Assume:

- (v) $v \in C^2(\mathbb{R}; \mathbb{R})$ is nonincreasing, $v(0) = V$ and $v(R) = 0$;
- ($\nu$) $\nu \in (C^2 \cap W^{1,\infty})(\mathbb{R}^N; \mathbb{R}^N)$ and $\operatorname{div} \nu \in (W^{1,1} \cap W^{1,\infty})(\mathbb{R}^N; \mathbb{R})$;
- ($\mathcal{I}$) $\mathcal{I} \in C^0\bigl(L^1(\mathbb{R}^N; [0, R]); C^2(\mathbb{R}^N; \mathbb{R}^N)\bigr)$, and there are an increasing $C_{\mathcal{I}} \in L^\infty_{\mathrm{loc}}([0, \infty); [0, \infty))$ and a constant $K_{\mathcal{I}}$ such that, for all $r, r_1, r_2 \in L^1(\mathbb{R}^N; [0, R])$,

    $$
    \|\mathcal{I}(r)\|_{W^{1,\infty}} \le C_{\mathcal{I}}(\|r\|_{L^1}), \quad \|\operatorname{div} \mathcal{I}(r)\|_{L^1} \le C_{\mathcal{I}}(\|r\|_{L^1}), \quad \|\nabla \operatorname{div} \mathcal{I}(r)\|_{L^1} \le C_{\mathcal{I}}(\|r\|_{L^1}),
    $$

    $$
    \|\mathcal{I}(r_1) - \mathcal{I}(r_2)\|_{L^\infty} \le K_{\mathcal{I}} \|r_1 - r_2\|_{L^1}, \qquad \|\mathcal{I}(r_1) - \mathcal{I}(r_2)\|_{L^1} + \|\operatorname{div}(\mathcal{I}(r_1) - \mathcal{I}(r_2))\|_{L^1} \le K_{\mathcal{I}} \|r_1 - r_2\|_{L^1}.
    $$

**Theorem (Colombo–Garavello–Lécureux-Mercier).** Assume (v), ($\nu$) and ($\mathcal{I}$). For every $\rho_0 \in (L^1 \cap \mathrm{BV})(\mathbb{R}^N; [0, R])$ there is a unique weak entropy solution $\rho \in C^0\bigl([0, \infty); L^1(\mathbb{R}^N; [0, R])\bigr)$ of $\partial_t \rho + \operatorname{div}\bigl(\rho\, v(\rho)(\nu(x) + \mathcal{I}(\rho)(x))\bigr) = 0$, $\rho(0, \cdot) = \rho_0$, and $\|\rho(t)\|_{L^1} = \|\rho_0\|_{L^1}$ for a.e. $t \ge 0$. The deviation $\mathcal{I}(\rho) = -\varepsilon \nabla(\rho * \eta) / \sqrt{1 + \|\nabla(\rho * \eta)\|^2}$ with $\varepsilon > 0$ and $\eta \in C_c^3(\mathbb{R}^N; [0, \infty))$, $\int \eta = 1$, satisfies ($\mathcal{I}$).

## Depends on

- [Colombo–Garavello–Lécureux-Mercier nonlocal macroscopic crowd model](colombo-garavello-lecureux-mercier-nonlocal-crowd-model.md)

## Proof depends on

- [Colombo–Garavello–Lécureux-Mercier nonlocal macroscopic crowd model](colombo-garavello-lecureux-mercier-nonlocal-crowd-model.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)

## Sources

- [R. M. Colombo, M. Garavello, and M. Lécureux-Mercier, A class of nonlocal models for pedestrian traffic, *Math. Models Methods Appl. Sci.* 22 (2012), 1150023](https://doi.org/10.1142/S0218202511500230), Section 2: hypotheses (v), ($\nu$) and (I.1)–(I.3), Definition 2.1 and Theorem 2.3; Section 3.1, Lemma 3.2 (numbering of arXiv:1104.2985v2).
