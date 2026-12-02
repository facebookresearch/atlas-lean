# Huffman codes are optimal prefix-free codes

Let $L$ be a list of symbol–weight pairs with
natural-number weights, over a symbol type with decidable equality, and suppose Huffman's
algorithm returns the tree $T$ on $L$. For a symbol $a$, let $c_T(a)$ be the root-to-leaf path of
$a$ in $T$, with false for a left edge and true for a right edge (the empty word if $a$ labels no
leaf), so that the lone symbol of a one-leaf tree gets the empty word. Then $c_T$ is prefix-free on
the symbols of $L$, and every binary code $c$ that is prefix-free on the symbols of $L$ satisfies
$\sum_{(a, w) \in L} w \, |c_T(a)| \le \sum_{(a, w) \in L} w \, |c(a)|$.
