# No Observed Ancestor Of Latent

For a Bayesian network with latent node set $L$, no latent
node is a descendant of an observed node: for every $u \in L$ and every $w \notin L$, $u$ is not a
descendant of $w$.

## Sources

- J. Tian and J. Pearl, "A general identification condition for causal effects", AAAI 2002, https://cdn.aaai.org/AAAI/2002/AAAI02-085.pdf, p. 569: "Assuming that no $U$ variable is a descendant of any $V$ variable (called a semi-Markovian model)" (hyphen at a line break restored).
- J. Tian and J. Pearl, "On the identification of causal effects", technical report R-290-L, http://ftp.cs.ucla.edu/pub/stat_ser/R290-L.pdf, Section 2: "If, in a Markovian model with unobserved variables, each unobserved variable is a root node with exactly two observed children, then the corresponding model is called a semi-Markovian model." The technical report is unrefereed.
