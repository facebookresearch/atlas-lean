# Splitting right sides

Let $A$ be a set of attributes with decidable equality, $\mathit{attrs}$ a list of attributes and
$l$ a list of functional dependencies over $A$. The list obtained by splitting right sides replaces
each dependency $X \to Y$ of $l$, in order, by the dependencies $X \to \{a\}$ for the entries $a$ of
$\mathit{attrs}$ that belong to $Y$, in their order in $\mathit{attrs}$ and once for each time they
occur there. An attribute of $Y$ that does not occur in $\mathit{attrs}$ gives no dependency.
