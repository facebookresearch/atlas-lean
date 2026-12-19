# Internal branches of a reconstructed tree

The internal branches of a tree $T$ at age $t$ form a list of pairs (endpoint age, length), defined recursively. A single tip has the empty list. A tree whose root has age $x$ and subtrees $L$ and $R$ has the pair $(x,t-x)$, followed by the internal branches of $L$ at age $x$ and then those of $R$ at age $x$; its first pair is the stem.
