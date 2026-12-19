# Boolean PCF with algebraic operations and handlers

Fix a finite list of distinct operation names $\sigma_1,\ldots,\sigma_r$ and a global assignment $A(\sigma_i)=b_i\to b'_i$, where $b_i,b'_i\in\{\mathbf{unit},\mathbf{bool}\}$. Choose shallow or deep handling throughout. Keep the simple types, value forms and typing rules of call-by-value Boolean PCF, with extended expressions in all expression positions. Add two expression forms:

- $\sigma_i(V;W)$ invokes operation $i$ with operand $V$ and explicit continuation $W$. It has type $\tau$ in context $\Gamma$ if $\Gamma\vdash V:b_i$ and $\Gamma\vdash W:b'_i\to\tau$. Both slots take values. In open terms a variable bound to a value can stand for it in either slot, as in $\lambda x.\sigma_i(x;W)$.
- $\mathbf{with}\ H\ \mathbf{handle}\ M$ has type $\rho$ if $\Gamma\vdash M:\tau$ and $\Gamma\vdash H:\tau\Rightarrow\rho$.

A handler $H$ has one return clause $\mathbf{return}(x)\mapsto M_0$ and one clause $\sigma_i(x;c)\mapsto M_i$ for each operation. Each clause binds its displayed variables only in its own body. The judgement $\Gamma\vdash H:\tau\Rightarrow\rho$ requires

$$
\Gamma,x:\tau\vdash M_0:\rho,\qquad
\Gamma,x:b_i,c:b'_i\to\delta\vdash M_i:\rho\quad(1\le i\le r),
$$

where $\delta=\tau$ for shallow handling and $\delta=\rho$ for deep handling. Thus the type of the resumption $c$ depends on whether the handler will run again when $c$ is called.

## Depends on

- [Base types of Boolean PCF](../base-ty.md)
- [Unit](../unit.md)
- [Bool](../bool.md)
- [Types of Boolean PCF](../ty.md)
- [Expressions of Boolean PCF](../expr.md)
- [Values of Boolean PCF](../is-value.md)
- [Typing of Boolean PCF](../has-type.md)
- [Boolean PCF and its reachability problem](../boolean-pcf-and-its-reachability-problem.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, pp. 2–3 (base language), §3.2, p. 6, Figure 3 and the shallow variant immediately below the syntax (typing), §§3.2.1–3.2.2, pp. 7–8 (value variables in operation arguments). The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
