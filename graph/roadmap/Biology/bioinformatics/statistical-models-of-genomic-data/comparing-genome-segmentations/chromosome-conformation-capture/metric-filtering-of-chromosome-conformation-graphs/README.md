# Metric filtering of chromosome conformation graphs

Selecting a high-confidence subset of chromosome conformation capture (3C, 4C, Hi-C) interactions whose implied spatial distances are mutually consistent with a metric, before embedding the genome in three dimensions. Consistency is required along all short paths (triangles in the most lenient version), and the resulting maximum-reward subgraph problems are NP-hard but admit set-cover approximations. Applied to yeast 4C data, triangle-consistent filtering kept more total confidence than a standard 1% false-discovery filter while giving 3D embeddings with lower error and less sensitivity to initialization.

- [NP-hardness of consistent path filtering](np-hardness-of-consistent-path-filtering.md)
- [NP-hardness of consistent path filtering with unit rewards](np-hardness-of-consistent-path-filtering-with-unit-rewards.md)
- [Consistent filterings are covers of the violated triangles](consistent-filterings-are-triangle-covers.md)
- [Optimal consistent filterings are minimum-weight triangle covers](optimal-filterings-are-minimum-weight-covers.md)
- [LP rounding for consistent filtering is a 3-approximation](lp-rounding-for-consistent-filtering.md)

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), the application to yeast 4C data, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
