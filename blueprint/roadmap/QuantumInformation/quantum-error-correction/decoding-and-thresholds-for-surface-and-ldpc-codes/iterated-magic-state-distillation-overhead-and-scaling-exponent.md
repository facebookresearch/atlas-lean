# Iterated magic-state distillation overhead and polylogarithmic scaling exponent

Recursively applying an $n$-to-$k$ magic-state distillation subroutine whose output error rate is $O(p^d)$ for input error rate $p$, with the inputs of every subroutine taken from different subroutines one level down, distills magic states of any target error rate $\varepsilon$ from raw states below a threshold at a cost of $O(\log^\gamma(1/\varepsilon))$ raw states per output, with $\gamma = \log(n/k)/\log d$ ($\log_3 15 \approx 2.465$ for $15$-to-$1$). This bounds the cost from above; it is not an optimality statement.

**Setting.** (Bravyi–Haah 2012, Section VI) An elementary distillation subroutine, built from a triorthogonal matrix as in Bravyi–Haah Section V, takes $n$ magic states with error rate $p$ and, when it succeeds, which happens with probability $P_s(p)$, outputs $k$ magic states with error rate $q(p) = O(p^d)$, where $d$ is the distance of the subroutine. The full protocol applies the subroutine recursively: every input of a level-$m$ subroutine is an output of a level-$(m-1)$ subroutine. When the number $N$ of distilled magic states is large, the rounds can be organized so that the $n$ inputs of any subroutine at level $m$ have been distilled by different subroutines at level $m-1$, which allows correlations between errors to be disregarded.

**(1) Distillation cost.** (Bravyi–Haah 2012, Section VI, equations (22)–(23)) Neglecting fluctuations in the number of successful subroutines, analyse the protocol through the average yield $\Gamma(p) = k P_s(p)/n$, which is approximately $k/n$ for small $p$. Then the distillation cost $C(\varepsilon)$, the number of raw states consumed per distilled magic state of error rate at most $\varepsilon$, satisfies

$$
C(\varepsilon) = O\!\left(\log^{\gamma}(1/\varepsilon)\right), \qquad \gamma = \frac{\log(n/k)}{\log d},
$$

provided the raw error rate is below a constant threshold that depends on the chosen triorthogonal matrix.

**(2) Examples.** For the Bravyi–Kitaev $15$-to-$1$ protocol on inputs of error rate $p$, the subroutine succeeds with probability $\bigl(1 + 15(1 - 2p)^8\bigr)/16$, the threshold is $p \approx 0.141$, the output error rate is approximately $35 p^3$ for small $p$, and $r$ levels of recursion distill one magic state of error rate about $\frac{1}{\sqrt{35}}\bigl(\sqrt{35}\,p\bigr)^{3^r}$ from about $15^r$ raw states, neglecting fluctuations in the number of successful attempts (Bravyi–Kitaev 2005, Section VI, equations (35)–(39)); its cost is $O(\log^\gamma(1/\varepsilon))$ with $\gamma = \log_3 15 \approx 2.465$ (Bravyi–Haah 2012, Section I). The Bravyi–Haah subroutines take $3k + 8$ magic states with error rate $p$ to $k$ magic states with error rate $O(p^2)$, for an arbitrary even integer $k$, and give cost $O(\log^\gamma(1/\varepsilon))$ with $\gamma = \log_2((3k + 8)/k) = \log_2(3 + 8/k)$, which tends to $\log_2 3 \approx 1.585$ as $k$ grows (Bravyi–Haah 2012, Section II).

## Expansion

Derived here; no cited source states it. Suppose the subroutine satisfies $q(p) \le A p^d$ for every input error rate $p$ that occurs, with constants $A > 0$ and $d \ge 2$, and that $1 - P_s(p) \le B p$ and $P_s(p) \ge P_{\min} > 0$ for constants $B$ and $P_{\min}$; suppose also that the inputs of each level are arranged as in the Setting, so that this bound can be applied level by level. Write $p_m$ for the error rate after $m$ levels and $u_m = A^{1/(d-1)} p_m$. Then $u_{m+1} \le u_m^d$, so $u_m \le u_0^{d^m}$, and if $p_0 \le \frac{1}{2} A^{-1/(d-1)}$ then

$$
p_m \le A^{-1/(d-1)}\bigl(A^{1/(d-1)} p_0\bigr)^{d^m} \le A^{-1/(d-1)}\, 2^{-d^m}.
$$

For a target $\varepsilon < p_0$, the number of levels $m = \left\lceil \log_d \log_2\!\bigl(1/(A^{1/(d-1)} \varepsilon)\bigr) \right\rceil$ therefore gives $p_m \le \varepsilon$, and $d^m \le d \log_2\!\bigl(1/(A^{1/(d-1)} \varepsilon)\bigr) = O(\log(1/\varepsilon))$. Each level consumes $n/k$ inputs per output on success, so the expected number of raw states per output is at most $(n/k)^m \prod_{j=0}^{m-1} P_s(p_j)^{-1}$. Here $(n/k)^m = (d^m)^{\log_d(n/k)} = O(\log^{\gamma}(1/\varepsilon))$ with $\gamma = \log_d(n/k)$, and the product is bounded independently of $m$ because $\sum_j p_j$ converges. For the $15$-to-$1$ protocol, the coefficient $35$ describes only the leading small-error behaviour, so a constant $A$ valid over the whole range of inputs has to be fixed separately.

## Depends on

- [Magic states](../fault-tolerant-gates/magic-state.md)
- [Fifteen-to-one distillation of $H$-type magic states](../fault-tolerant-gates/fifteen-to-one-distillation-of-h-type-magic-states.md)
- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)

## Proof depends on

- [Fifteen-to-one distillation of $H$-type magic states](../fault-tolerant-gates/fifteen-to-one-distillation-of-h-type-magic-states.md)
- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)

## Sources

- S. Bravyi and A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*, Phys. Rev. A 71 (2005), 022316, Section VI, equations (35)–(39) (read as arXiv:quant-ph/0403025v2). <https://doi.org/10.1103/PhysRevA.71.022316>
- S. Bravyi and J. Haah, *Magic-state distillation with low overhead*, Phys. Rev. A 86 (2012), 052329, Sections I–II and Section VI, equations (21)–(23) (read as arXiv:1209.2426v1). <https://doi.org/10.1103/PhysRevA.86.052329>
