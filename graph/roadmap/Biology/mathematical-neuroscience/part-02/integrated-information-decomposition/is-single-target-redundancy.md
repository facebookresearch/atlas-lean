# Is Single Target Redundancy

A single-target redundancy $\mathrm{Red}(d, \alpha, t)$ ($d = \mathrm{false}$: past sources,
future target; $d = \mathrm{true}$: future sources, past target) satisfies two conditions.
Self-redundancy: for nonempty $a$ and $b$, $\mathrm{Red}(\mathrm{false}, \{a\}, b)$ and
$\mathrm{Red}(\mathrm{true}, \{b\}, a)$ both equal the real mutual information, in bits, between the
past subvector on $a$ and the future subvector on $b$. Subset equality: for either $d$, a nonempty
family $\alpha$ of nonempty sets, a nonempty target $t$, $a \in \alpha$ and $a \subseteq b$, adding
$b$ to $\alpha$ leaves $\mathrm{Red}(d, \alpha, t)$ unchanged. The joint law is on arbitrary
measurable state spaces; finite total mutual information is assumed in the fifteen-for-free
statement.
