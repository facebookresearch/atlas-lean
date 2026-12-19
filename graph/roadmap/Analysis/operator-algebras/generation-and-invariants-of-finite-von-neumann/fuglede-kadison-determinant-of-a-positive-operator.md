# Fuglede–Kadison determinant of a positive operator

**Definition (Elek and Szabó, Section 1.5, p. 5).** Let $\Gamma$ be a countable group, let $\mathcal N\Gamma$ be its group von Neumann algebra, and write $\operatorname{Tr}_\Gamma$ for the usual group trace. For an integer $d\ge 1$, extend this trace to $d\times d$ matrices by $\operatorname{Tr}_\Gamma((a_{ij}))=\sum_{i=1}^d\operatorname{Tr}_\Gamma(a_{ii})$, without a factor of $1/d$.

For a positive self-adjoint $\Delta\in M_d(\mathcal N\Gamma)$ and $\lambda\ge 0$, set $F_\Delta(\lambda)=\operatorname{Tr}_\Gamma(\chi_{[0,\lambda]}(\Delta))$, where $\chi_{[0,\lambda]}(\Delta)$ is the spectral projection onto $[0,\lambda]$. Write $dF_\Delta$ for the measure associated with this spectral density. The logarithm of the Fuglede–Kadison determinant is

$$
\log\det_{\mathcal N}(\Delta)=
\begin{cases}
\displaystyle\int_{(0,\infty)}\log(\lambda)\,dF_\Delta(\lambda), & \text{if the integral converges},\\
-\infty, & \text{otherwise}.
\end{cases}
$$

The integral excludes the spectral mass at zero.

## Sources

- G. Elek and E. Szabó, *Hyperlinearity, essentially free actions and $L^2$-invariants. The sofic property*, Math. Ann. 332 (2005), 421–441, <https://doi.org/10.1007/s00208-005-0640-8>: Section 1.5, p. 5 of [arXiv:math/0408400v2](https://arxiv.org/pdf/math/0408400v2#page=5), from the matrix trace convention through the definition of $\log\det_{\mathcal N}(\Delta)$.
