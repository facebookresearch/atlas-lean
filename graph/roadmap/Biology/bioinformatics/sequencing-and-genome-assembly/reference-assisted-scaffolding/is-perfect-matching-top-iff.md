# Perfect completions of the red matching

Let every block occur exactly once in the assembly
`A`, and let the graph `T` contain the red edges of `A`. Then `T` is a perfect matching of the block
extremities exactly when its other edges, those of `T \ adjGraph A`, lie between ends of contigs of
`A` and form a perfect matching of these ends.

## Sources

- M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.4 (the vertices with a red edge are removed before computing a perfect matching, and their edges are added back afterwards).
