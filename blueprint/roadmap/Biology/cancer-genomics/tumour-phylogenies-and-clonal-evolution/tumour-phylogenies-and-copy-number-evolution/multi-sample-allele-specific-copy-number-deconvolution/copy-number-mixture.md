# Allele-specific copy-number mixture of clones in tumour samples

For segments `s : S`,
clones `i : ι` and samples `p : P`: clone `i` carries `a s i` copies of allele A and `b s i`
copies of allele B of segment `s`; the clone `normal` has `a s normal = b s normal = 1` at every
segment; and the proportions of the clones in sample `p` are the weights `(u p).weights i` of a
point `u p` of the standard simplex on `ι`, which are nonnegative and sum to `1`.

## Sources

- S. Zaccaria and B. J. Raphael, Nature Communications 11 (2020) 4301, Methods, section "HATCHet algorithm", for `m` segments, `n` clones, of which clone 1 is the normal one, and `k` samples; indexing by arbitrary types is original to this formalization.
