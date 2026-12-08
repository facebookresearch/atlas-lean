# The tent network computes the iterated tent map

Construction half of Theorem 5.1 of Telgarsky's deep learning theory lecture notes (after M. Telgarsky, Benefits of depth in neural networks, COLT 2016): for every $k$ and real $x$, the
output of the first $2k$ layers of the tent network on input $x$ is the $k$-fold tent iterate of $x$.
Reading the network's definition, these $2k$ layers use $3k$ ReLU nodes, three per block counting the
readout ReLU, so $k = L^2 + 2$ gives $3L^2 + 6$ nodes and $2L^2 + 4$ layers; this theorem does not
prove those counts. No approximation or learnability claim is made.
