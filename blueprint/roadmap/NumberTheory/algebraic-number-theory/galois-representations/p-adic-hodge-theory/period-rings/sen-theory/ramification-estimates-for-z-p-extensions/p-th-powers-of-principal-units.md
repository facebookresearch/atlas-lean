# p-th powers of principal units

Let $K$ be a complete discretely valued field of characteristic $0$ whose residue field has characteristic $p > 0$, $v_K$ its normalized valuation, and $e = v_K(p)$. For a real number $v > 0$ put $U_v = \{u \in \mathcal{O}_K : v_K(u - 1) \ge v\}$, a subgroup of $\mathcal{O}_K^\times$, and $U_v^p = \{u^p : u \in U_v\}$. Then

$$\begin{cases} U_v^p \subseteq U_{pv}, & \text{if } v \le \dfrac{e}{p-1}, \\ U_v^p = U_{v + e}, & \text{if } v > \dfrac{e}{p-1}. \end{cases}$$

For $u = 1 + y$ with $v_K(y) \ge v$, the binomial expansion $(1 + y)^p - 1 = py + \sum_{1 < j < p} \binom{p}{j} y^j + y^p$, whose middle terms have valuation at least $e + 2v_K(y)$, gives $v_K((1 + y)^p - 1) \ge \min(e + v_K(y), p\,v_K(y))$, hence the inclusions $U_v^p \subseteq U_{pv}$ and $U_v^p \subseteq U_{v+e}$ in the two cases, with $v_K((1 + y)^p - 1) = e + v_K(y)$ when $v_K(y) > e/(p-1)$. The reverse inclusion $U_{v+e} \subseteq U_v^p$ in the second case follows by successive approximation, using that $K$ is complete. Fontaine–Ouyang use these facts, which they call well known, in the proof of their Proposition 1.85.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Proposition 1.85, p. 33 ("$U_v^p \subset U_{pv}$, if $v \le \frac{e_G}{p-1}$; $U_v^p = U_{v+e}$, if $v > \frac{e_G}{p-1}$").
