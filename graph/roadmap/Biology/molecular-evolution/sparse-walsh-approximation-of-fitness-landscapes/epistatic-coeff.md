# Epistatic coefficient of a fitness landscape

For a fitness landscape `W : {0, 1}^ι → ℝ` on
the genotypes and an index `h ∈ {0, 1}^ι`, the Walsh–Fourier coefficient

`E_W(h) = Ŵ(S_h) = 2^{-|ι|} ∑_g (-1)^{g · h} W(g)`

of `W` at the support `S_h = {i : h_i = 1}` of `h`, where `g · h` is the number of loci `i` with
`g_i = h_i = 1`. A genotype or an index is a function `ι → Bool`, with `true` for `1`.

## Sources

- D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, *J. Stat. Phys.* 172 (2018), Sect. 2.2, Eq. (1), read on Europe PMC (PMC5986866), which has no page numbers.
