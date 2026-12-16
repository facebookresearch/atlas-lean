# Lookup of a newly inserted key in a finite dependent map

Let $\alpha$ be a type with decidable equality, $\beta$ a family of types indexed by $\alpha$,
$s$ a finite dependent map from $\alpha$ to $\beta$, $a \in \alpha$, and $b \in \beta(a)$.
Looking up $a$ in the finite map obtained by inserting the binding $a \mapsto b$ into $s$
returns $\mathrm{some}(b)$.
