# Fixed-point ring encoding: results in range are recovered

Let $q > 2^k$ and let
$\bar a, \bar b$ be integers, for instance in $\mathbb{Z}_{\langle k\rangle}$. For each
$\circ \in \{+, -, \cdot\}$, if $\bar a \circ \bar b \in \mathbb{Z}_{\langle k\rangle}$, then
$\bar a \circ \bar b$ is the only $\bar x \in \mathbb{Z}_{\langle k\rangle}$ with
$\mathrm{fld}(\bar x) = \mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b)$, and the signed residue
`ZMod.valMinAbs` of $\mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b)$ is $\bar a \circ \bar b$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, which states the identity $\bar a \circ \bar b = \mathrm{fld}^{-1}(\mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b))$ for $\bar a, \bar b \in \mathbb{Z}_{\langle k\rangle}$ without the range condition, and §3.3, which computes a product "if overflow does not occur".
