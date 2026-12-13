# Splay-tree insertion and the book's insertion agree

For every key $x$ and every binary
tree $t$ over a linearly ordered type, the splay-tree insertion of $x$ into $t$ (splay, then
split) and the book's insertion of $x$ into $t$ (splay, then rebuild around the new root; Nipkow,
FDSA §21.1) are the same tree, whether or not $t$ is a binary search tree. Suppose that splaying
$x$ in $t$ gives the tree with root key $a$, left subtree $L$ and right subtree $R$. If $x < a$,
the search for $x$ turned right at every node of the right spine of $L$, so every key on that
spine is smaller than $x$; splitting the splayed tree at $x$ thus gives $L$ and the tree with
root key $a$, empty left subtree and right subtree $R$, which are the two subtrees that the book
puts under the new root $x$. The case $a < x$ is the mirror image, and the cases $x = a$ and $t$
empty are immediate.
