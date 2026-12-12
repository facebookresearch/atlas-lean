# Milner's context lemma for PCF

For PCF terms $t$ and $u$ of type $A$ in typing context
$\Gamma$, $t$ contextually approximates $u$ if and only if, for every substitution $\sigma$ of
closed terms for the variables of $\Gamma$, the closed term $t\sigma$ applicatively approximates
$u\sigma$: whenever closed terms $P_1, \ldots, P_k$ make $t\sigma\,P_1 \cdots P_k$ a term of the
ground type of natural numbers that evaluates to a numeral $n$, the term
$u\sigma\,P_1 \cdots P_k$ also evaluates to $n$.
