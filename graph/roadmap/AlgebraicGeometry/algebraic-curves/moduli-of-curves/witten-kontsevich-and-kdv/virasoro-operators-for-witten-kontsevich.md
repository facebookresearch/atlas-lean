# Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series

The Witten–Kontsevich Virasoro operators $\{L_m\}_{m \ge -1}$ are explicit second-order linear differential operators in $(t_0, t_1, \dots)$ forming a representation of the half-Virasoro Lie algebra $[L_m, L_n] = (m - n) L_{m+n}$ without central extension.

Let $(2k - 1)!! := \prod_{j=1}^k (2j - 1)$ for $k \ge 1$, with $(-1)!! := 1$. On formal series in $(t_0, t_1, \dots)$ with genus parameter $\hbar$, define the operators:

$$L_{-1} := -\frac{\partial}{\partial t_0} + \frac{t_0^2}{2\hbar^2} + \sum_{k \ge 0} t_{k+1} \frac{\partial}{\partial t_k},$$

$$L_0 := -\frac{3}{2} \frac{\partial}{\partial t_1} + \sum_{k \ge 0} \frac{2k + 1}{2} t_k \frac{\partial}{\partial t_k} + \frac{1}{16},$$

and for every integer $m \ge 1$:

$$L_m := -\frac{(2m + 3)!!}{2^{m+1}} \frac{\partial}{\partial t_{m+1}} + \sum_{k \ge 0} \frac{(2k + 2m + 1)!!}{2^{m+1} (2k - 1)!!} t_k \frac{\partial}{\partial t_{k+m}} + \frac{\hbar^2}{2^{m+2}} \sum_{\substack{a, b \ge 0 \\ a + b = m - 1}} (2a + 1)!!\,(2b + 1)!! \frac{\partial^2}{\partial t_a \partial t_b}.$$

Direct calculation of commutators shows that for all integers $m, n \ge -1$,

$$[L_m, L_n] = (m - n) L_{m+n}.$$

The system $L_m Z = 0$ ($m \ge -1$) is called the **Virasoro constraints** on $Z(\mathbf{t}; \hbar)$.

## Depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Proof depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Sources

- R. Dijkgraaf, H. Verlinde, and E. Verlinde, *Loop equations and Virasoro constraints in non-perturbative two-dimensional quantum gravity*, Nuclear Phys. B 348 (1991), §2, eq. (2.8)–(2.11), pp. 435–456, [https://doi.org/10.1016/0550-3213(91)90199-8](https://doi.org/10.1016/0550-3213(91)90199-8).
- M. Fukuma, H. Kawai, and R. Nakayama, *Continuum Schwinger–Dyson equations and universal structures in two-dimensional quantum gravity*, Internat. J. Modern Phys. A 6 (1991), §2, pp. 1385–1406, [https://doi.org/10.1142/S0217751X91000733](https://doi.org/10.1142/S0217751X91000733).
- V. Kac and A. Schwarz, *Geometric interpretation of the partition function of 2D gravity*, Phys. Lett. B 257 (1991), §2, pp. 329–334, [https://doi.org/10.1016/0370-2693(91)91901-7](https://doi.org/10.1016/0370-2693(91)91901-7).
