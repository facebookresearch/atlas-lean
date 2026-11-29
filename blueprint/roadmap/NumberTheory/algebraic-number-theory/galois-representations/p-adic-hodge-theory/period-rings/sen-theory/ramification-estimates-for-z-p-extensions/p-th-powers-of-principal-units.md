# p-th powers of principal units

Let $B$ be a complete discrete valuation ring with maximal ideal $\mathfrak{m}$, $p$ a prime with $(p) = \mathfrak{m}^e$, and for a real number $v$ let $U_v = \{u \in B^\times : u - 1 \in \mathfrak{m}^{\lceil v \rceil_+}\}$. Then

$$\begin{cases} U_v^p \subseteq U_{pv}, & \text{if } v \le \dfrac{e}{p-1}, \\ U_v^p = U_{v + e}, & \text{if } v > \dfrac{e}{p-1}. \end{cases}$$

As background, not proved here: for the ring of integers $B$ of a complete discretely valued field $K$ with normalized valuation $v_K$, the hypothesis says $e = v_K(p)$, and $U_v$ is the group of units $u$ with $v_K(u - 1) \ge v$, the form in which Fontaine–Ouyang use these facts.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Proposition 1.85, p. 33 ("$U_v^p \subset U_{pv}$, if $v \le \frac{e_G}{p-1}$; $U_v^p = U_{v+e}$, if $v > \frac{e_G}{p-1}$").
