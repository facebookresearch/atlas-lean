# Initial forms and initial ideals over a valued field

Given a valued field $(K, v)$ with value group splitting $w \mapsto t^w$ and residue field $\mathbb{k}$, the initial form $\operatorname{in}_w(f) \in \mathbb{k}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ extracts the minimal-$v$-weight terms of $f$, and $\operatorname{in}_w(I)$ is the ideal they generate.

Let $(K, v)$ be a field with valuation $v : K \to \mathbb{R} \cup \{\infty\}$, value group $\Gamma_v = v(K^\times) \subseteq \mathbb{R}$, valuation ring $R_K$, and residue field $\mathbb{k} = R_K / \mathfrak{m}_K$. Assume a group homomorphism $\Gamma_v \to K^\times$, $\gamma \mapsto t^\gamma$ splitting $v$ (which exists whenever $K$ is algebraically closed, since $\Gamma_v$ is divisible).

For a nonzero Laurent polynomial $f = \sum_{u \in \operatorname{supp}(f)} c_u x^u \in K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ and weight vector $w \in \Gamma_v^n$, let $W = \operatorname{trop}(f)(w) = \min_u (v(c_u) + u \cdot w)$. The **initial form** of $f$ with respect to $w$ is the nonzero Laurent polynomial over $\mathbb{k}$:

$$\operatorname{in}_w(f) = \sum_{\substack{u \in \operatorname{supp}(f) \\ v(c_u) + u \cdot w = W}} \overline{t^{-v(c_u)} c_u}\; x^u \in \mathbb{k}[x_1^{\pm 1}, \dots, x_n^{\pm 1}],$$

where overline denotes reduction modulo $\mathfrak{m}_K$. For an ideal $I \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$, the **initial ideal** with respect to $w \in \Gamma_v^n$ is the ideal $\operatorname{in}_w(I) = \langle \operatorname{in}_w(f) : f \in I \setminus \{0\} \rangle \subseteq \mathbb{k}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$.

## Depends on

- [Laurent polynomials](../../varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Tropical polynomial and regular Newton subdivision](tropical-polynomial-and-regular-newton-subdivision.md)

## Proof depends on

None.

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 2.4, Definition 2.4.1 and Lemma 2.4.2, pp. 67–69.
