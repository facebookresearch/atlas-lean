# Tropical multiplicity of a maximal cell

The tropical multiplicity $m(\sigma)$ of a maximal $d$-dimensional cell $\sigma$ of $\operatorname{trop}(X)$ is the sum of lengths of local rings of minimal associated primes of the initial ideal $\operatorname{in}_w(I)$ at an interior weight $w \in \operatorname{relint}(\sigma) \cap \Gamma_v^n$.

Let $(K, v)$ be an algebraically closed nontrivially valued field with residue field $\mathbb{k}$ and value group $\Gamma_v$, and let $X = V(I) \subseteq (K^\times)^n$ be an irreducible $d$-dimensional closed subvariety defined by a prime ideal $I \subset K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$.

For any maximal $d$-dimensional cell $\sigma$ of the Gröbner polyhedral structure on $\operatorname{trop}(X)$ and any point $w \in \operatorname{relint}(\sigma) \cap \Gamma_v^n$, the initial ideal $\operatorname{in}_w(I) \subseteq \mathbb{k}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ is independent of $w$ and has finitely many minimal associated primes $P$ (all of dimension $d$). The **tropical multiplicity** of $\sigma$ is the positive integer

$$m(\sigma) = \sum_{P \in \operatorname{Min}(\operatorname{in}_w(I))} \operatorname{mult}\bigl(P, \operatorname{in}_w(I)\bigr),$$

where $\operatorname{mult}(P, J) = \operatorname{length}_{S_P}(S_P / J S_P)$ for $S = \mathbb{k}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$. When $X = V(f)$ is an irreducible hypersurface, $m(\sigma)$ coincides with the lattice length $|F_\sigma \cap \mathbb{Z}^n| - 1$ of the dual edge $F_\sigma$ in $\Delta_v(f)$.

## Depends on

- [Initial forms and initial ideals over a valued field](initial-form-and-initial-ideal-over-valued-field.md)
- [Gröbner complex of a homogeneous ideal over a valued field](grobner-complex-over-a-valued-field.md)
- [Initial-ideal characterization of tropical varieties](monomial-free-initial-ideal-characterization-of-tropicalization.md)

## Proof depends on

None.

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 3.4, Definition 3.4.3 and Lemma 3.4.6, pp. 122–125.
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Section 13, pp. 177–179.
