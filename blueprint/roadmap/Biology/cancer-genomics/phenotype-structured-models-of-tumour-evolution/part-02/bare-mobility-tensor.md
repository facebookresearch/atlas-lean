# Mobility tensor of bare mobilities

For bare mobilities $m_1, \dots, m_L$ and
$u \in \mathbb R^L$, $C_{ij}(u) = m_i(u_i)\big(\delta_{ij} - m_j(u_j) / \sum_k m_k(u_k)\big)$;
with Lean's $x / 0 = 0$ this is the diagonal matrix $\operatorname{diag}(m_i(u_i))$ when
$\sum_k m_k(u_k) = 0$.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Eq. (2.43).
