# Alternative splicing event codes

A site-based definition of alternative splicing events between transcripts and a string code that classifies them.

Sammeth, Foissac and Guigó compare two transcripts $S^t$ and $S^u$ of a locus site by site, a site being an exon boundary with a genomic position and a type. A site is *variable* if exactly one of the two transcripts uses it and *common* if both do. A variable site is an *alternative splice site* if it is a splice donor or acceptor and lies in the genomic region of both transcripts; Definition 3 prints this condition with non-strict inequalities between positions, and its restatement inside Definition 4 with strict ones. An *AS event* is a run of variable sites, in genomic order, between two common sites with only variable sites between them, such that the sites of each transcript in the run are consecutive in that transcript and at least one site of the run is an alternative splice site. A virtual site added before the first and after the last site of every transcript of a locus acts as a common site, so that events at the ends of the transcripts have common flanks too. Basing events on sites allows for interactions of the splicing machinery across exons and introns, and includes variations of transcription start and polyadenylation sites in the events at the ends of the transcripts. The AS code names the structure of an event; the source finds that most events fall into a few structural classes, alongside many minor configurations.

- [The AS code of an alternative splicing event](alternative-splicing-events-and-their-codes.md)

## Sources

- M. Sammeth, S. Foissac and R. Guigó, *A general definition and nomenclature for alternative splicing events*, PLoS Computational Biology 4(8): e1000147 (2008). <https://doi.org/10.1371/journal.pcbi.1000147> (PMCID: PMC2467475). Introduction (last paragraph); Results, "A General Definition of AS Event" (Definitions 1–4) and "A Flexible Code for Alternative Splicing Events"; Materials and Methods, "A Graph Theoretical Approach To Extract Pairwise AS Events".
