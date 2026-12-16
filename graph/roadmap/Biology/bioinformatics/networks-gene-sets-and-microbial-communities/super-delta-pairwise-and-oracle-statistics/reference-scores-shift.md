# Reference Scores shift

For any gene type with decidable equality, target `i`, panel and two real expression
arrays with arbitrary sample offsets `a,b`, `referenceScores(A+a,B+b,i,panel)` equals
`referenceScores(A,B,i,panel)` entry by entry, with the same order.
