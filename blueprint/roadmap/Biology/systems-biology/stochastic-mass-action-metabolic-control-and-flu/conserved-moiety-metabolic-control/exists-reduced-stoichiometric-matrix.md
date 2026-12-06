# Reduced coordinates for conserved pools

For a finite real stoichiometric matrix
of rank `q` with `p = |M| - q`, every conserved-pool presentation gives a unique reduced
matrix of rank `q`. Conservation relations annihilate the stoichiometric subspace, which
is exactly their common kernel. For every reference concentration `s_ref`, reduced
coordinates give an affine bijection onto the class with totals `T = L *ᵥ s_ref`.
The full and reduced matrices have the same flux kernel, and pool totals are constant
along absolutely continuous solutions of the stoichiometric ODE. Invertible changes of
both bases transform the reduced matrix and totals without changing the class. The
zero-dimensional cases give a singleton class when `q = 0` and an invertible coordinate
map with no pools when `p = 0`.

The dynamic clause is stated on every closed interval `[a, b]`, with `a ≤ b` and the ODE
holding almost everywhere with respect to Lebesgue measure. Concentrations range over
all of `ℝ^M`; no positivity or nonempty-index assumption is imposed. Smallbone et al. build
the link matrix from the linearly independent rows of `N ε'` and report Reder's stoichiometric
version `N = L' N_r'`, with `N_r'` the linearly independent rows of `N`; here `B` is any basis
of `im N` and `L` any basis of the left kernel.

## Sources

- K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes, "Towards a genome-scale kinetic model of cellular metabolism", BMC Systems Biology 4 (2010), article 6, doi:10.1186/1752-0509-4-6, Methods, "Control analysis", equations (5)–(7) and the paragraph after equation (11).
