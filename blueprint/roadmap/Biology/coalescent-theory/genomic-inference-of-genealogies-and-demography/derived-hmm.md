# Derived Hmm

The **Li–Stephens copying model with ancestral and derived emissions** (Speidel et al.,
Supplementary Note, Section 3.2), with weights in a field `R`: the model `LiStephens.hmm K ρ p` of
a target haplotype copying one of `K` reference haplotypes, with a uniform initial copied
haplotype and switch probability `ρ` between consecutive sites, with its emission weights
replaced by those of equation (12): copying the haplotype `k`, the observation `o`, made of the
panel's alleles `o.1` and the target allele `o.2`, has weight `p` when the target allele is
derived (`true`) and that of `k` ancestral (`false`), and `1 - p` otherwise.
