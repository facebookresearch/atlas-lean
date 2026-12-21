# Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions

For any formal series $Z = \exp(\sum_{g \ge 0} \hbar^{2g-2} F_g)$ with constant term $1$, the Virasoro constraints $L_m Z = 0$ ($m \ge -1$) are equivalent to the explicit Dijkgraaf–Verlinde–Verlinde (DVV) recursion on the correlators, which uniquely determines every coefficient from $\langle \tau_0^3 \rangle_0 = 1$.

Expanding $e^{-F} L_k e^F = 0$ for each $k \ge 1$ and extracting the coefficient of $\hbar^{2g-2} t_{d_1} \cdots t_{d_m}$ yields, for every $g \ge 0$, $k \ge 1$, and $S = (d_1, \dots, d_m) \in \mathbb{Z}_{\ge 0}^m$, the **DVV recursion**:

$$\langle \tau_{k+1} \prod_{i=1}^m \tau_{d_i} \rangle_g = \frac{1}{(2k + 3)!!} \left[ \sum_{j=1}^m \frac{(2k + 2d_j + 1)!!}{(2d_j - 1)!!} \langle \tau_{k+d_j} \prod_{i \ne j} \tau_{d_i} \rangle_g + \frac{1}{2} \sum_{a+b=k-1} (2a+1)!!\,(2b+1)!! \left( \langle \tau_a \tau_b \prod_{i=1}^m \tau_{d_i} \rangle_{g-1} + \sum_{\substack{g_1+g_2=g \\ I \sqcup J = \{1,\dots,m\}}} \langle \tau_a \prod_{i \in I} \tau_{d_i} \rangle_{g_1} \langle \tau_b \prod_{j \in J} \tau_{d_j} \rangle_{g_2} \right) \right].$$

Since every term on the right-hand side has strictly smaller $2g - 2 + n$ (reduced by $1$ on each term; each splitting factor also has strictly smaller $2g_r - 2 + n_r$ whenever $2g_r - 2 + n_r > 0$), induction on $2g - 2 + n$ together with $L_{-1}$ and $L_0$ proves that at most one formal series $Z = \exp(\sum_{g \ge 0} \hbar^{2g-2} F_g)$ satisfies $L_m Z = 0$ for all $m \ge -1$.

**Worked evaluations from the recursion:**

- $g = 2, n = 1, k = 3$ ($d_1 = 4$, $9!! = 945$): $\langle \tau_4 \rangle_2 = \frac{1}{945}\bigl[\frac{1}{2}(15 \cdot \frac{1}{24} + 9 \cdot \frac{1}{24} + 15 \cdot \frac{1}{24}) + \frac{1}{2} \cdot 9 \cdot (\frac{1}{24})^2\bigr] = \frac{105/128}{945} = \frac{1}{1152}$;
- $g = 2, n = 2$: $\langle \tau_2 \tau_3 \rangle_2 = \frac{29}{5760}$ and $\langle \tau_1 \tau_4 \rangle_2 = \frac{1}{384}$;
- $g = 3, n = 1$: $\langle \tau_7 \rangle_3 = \frac{1}{82944}$.

## Depends on

- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [Equivalence of $L_{-1} Z = 0$ and $L_0 Z = 0$ with the string and dilaton equations](string-and-dilaton-as-low-virasoro-constraints.md)

## Proof depends on

- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [Equivalence of $L_{-1} Z = 0$ and $L_0 Z = 0$ with the string and dilaton equations](string-and-dilaton-as-low-virasoro-constraints.md)

## Sources

- R. Dijkgraaf, H. Verlinde, and E. Verlinde, *Loop equations and Virasoro constraints in non-perturbative two-dimensional quantum gravity*, Nuclear Phys. B 348 (1991), §2, eq. (2.11), pp. 441–444, [https://doi.org/10.1016/0550-3213(91)90199-8](https://doi.org/10.1016/0550-3213(91)90199-8).
- D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, in *Handbook of Teichmüller Theory, Volume III*, EMS, 2012, §3.3, Theorem 3.7, pp. 705–708, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
