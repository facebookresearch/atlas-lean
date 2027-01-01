# Assembly

One assembly in a multiple alignment, with finitely many contigs of specified lengths.
Each row specifies a block, a contig, a physical start, a strand, and a nonempty set of occupied
columns within the block's shared width. It spans one position per occupied column, starting at
`start r`; its exclusive end is at most the contig length. On a reverse row the occupied columns
are read in decreasing order as physical positions increase. Other columns are gaps in that row;
a block absent from the assembly has no row.
