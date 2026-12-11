# Gröbner complex of a homogeneous ideal over a valued field

The Gröbner complex $\Sigma(I)$ of a homogeneous ideal $I \subseteq K[x_0, \dots, x_n]$ over a valued field $(K, v)$ with value group $\Gamma_v$ dense in $\mathbb{R}$ partitions $\mathbb{R}^{n+1}$ into $\Gamma_v$-rational polyhedral cells sharing the same initial ideal.

Let $(K, v)$ be a field with valuation $v : K \to \mathbb{R} \cup \{\infty\}$ having a splitting $\Gamma_v \to K^\times$ and value group $\Gamma_v = v(K^\times)$ dense in $\mathbb{R}$ (for example, when $K$ is algebraically closed and nontrivially valued), and let $I \subseteq K[x_0, \dots, x_n]$ be a homogeneous ideal. For each $w \in \Gamma_v^{n+1}$, define the open cell

$$C_I^{\circ}[w] = \{ w' \in \Gamma_v^{n+1} : \operatorname{in}_{w'}(I) = \operatorname{in}_w(I) \},$$

and let $C_I[w] = \overline{C_I^{\circ}[w]} \subseteq \mathbb{R}^{n+1}$ be its Euclidean closure.

Then $\Sigma(I) = \{ C_I[w] : w \in \Gamma_v^{n+1} \}$ is a finite $\Gamma_v$-rational polyhedral complex with support $\mathbb{R}^{n+1}$, called the **Gröbner complex** of $I$ (when $v$ is instead the trivial valuation, defining initial ideals directly over all $w \in \mathbb{R}^{n+1}$ gives the classical polyhedral Gröbner fan of $I$). For an ideal $J \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$, the Gröbner complex of its homogenization $J_{\mathrm{proj}} \subseteq K[x_0, \dots, x_n]$ intersected with $\{w_0 = 0\}$ endows $\operatorname{trop}(V(J))$ with a canonical polyhedral complex structure.

## Depends on

- [Initial forms and initial ideals over a valued field](initial-form-and-initial-ideal-over-valued-field.md)

## Proof depends on

None.

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 2.5, Theorem 2.5.3 and Proposition 2.5.7, pp. 74–79.
