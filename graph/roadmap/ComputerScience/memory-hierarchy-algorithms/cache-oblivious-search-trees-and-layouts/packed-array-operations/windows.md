# Windows in a packed memory array

Take $2^h$ segments of $s$ slots each, with $h,s$ natural numbers. In the implicit perfect binary tree with these segments as leaves, number the nodes at each depth from left to right starting at zero. At depth $d\le h$, node $i<2^d$ has *window*

$$
\{p\in\mathbb N : iw\le p < (i+1)w\},\qquad w=s\,2^{h-d}.
$$

The root has the entire array as its window. At depth $h$ each window is one segment. If $s=0$ every window is empty. The same formula defines a set for arbitrary natural numbers $d,i$, using $\max(h-d,0)$ in the exponent even when the indices do not describe a node.

## Sources

- Michael A. Bender, Erik D. Demaine and Martín Farach-Colton, [*Cache-Oblivious B-Trees*](https://erikdemaine.org/papers/CacheObliviousBTrees_SICOMP/paper.pdf), SIAM Journal on Computing 35(2) (2005), §2.3, p. 8 of the authors' copy, for the tree and the subarray at each node. The interval formula uses equal segment sizes and zero-based indexing here.
