# Subsetting approximation of a fitness landscape

For a fitness landscape
`W : {0, 1}^ι → ℝ` and a finite set `K` of indices `h ∈ {0, 1}^ι`, the landscape

`W^{(K)}(g) = ∑_{h ∈ K} (-1)^{g · h} E_W(h)`,

where `g · h` is the number of loci `i` with `g_i = h_i = 1` and `E_W(h)` is the epistatic
coefficient of `W` at `h`.

## Sources

- D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, *J. Stat. Phys.* 172 (2018), Sect. 2.3, read on Europe PMC (PMC5986866), which has no page numbers.
