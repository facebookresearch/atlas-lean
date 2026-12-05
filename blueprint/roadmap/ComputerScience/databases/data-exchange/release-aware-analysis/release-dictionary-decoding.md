# Decoding a row with its release dictionary

A dictionary resolves a raw observation against the version that supplied it. It returns a stable occasion, a study unit and an optional value in a common unit, or reports failure. A missing value in a present row is a successful decode, not an absent row.

Let $R,L,O,U,X$ be types of releases, local row keys, stable occasion keys, study units and raw values. A pointer is $s=(r,l)\in R\times L$. Use a tagged type $\operatorname{Cell}(X)=\{\mathsf{missing}\}+X$; write $\mathsf{known}(x)$ for its right injection. Fix three partial maps with decidable lookup: a frozen table $T:R\times L\rightharpoonup\operatorname{Cell}(X)$, an identity map $J:R\times L\rightharpoonup O\times U$, and a dictionary $d:R\times X\rightharpoonup\mathbb N$. The codomain of $d$ uses one stipulated count unit across releases.

Define $D(s)$ with result type $\{\mathsf{error}\}+(O\times U\times\operatorname{Cell}(\mathbb N))$. If either $T(s)$ or $J(s)$ is undefined, return error. Otherwise write $J(s)=(o,u)$. A missing cell returns $(o,u,\mathsf{missing})$. For a known raw $x$, return $(o,u,\mathsf{known}(n))$ if $d(r,x)=n$ is defined, and error otherwise. No row is created by this operation.

## Example and boundary

Let alpha count single spots and beta count pairs. The pointers `(alpha,c)` with raw eight and `(beta,c)` with raw four decode to the same payload if both identity lookups assign the same occasion and tile. A present known zero remains known zero. A present missing cell needs an identity lookup but no numeric dictionary entry. An absent pointer fails even if a numeric zero could have been supplied. The identity map is an input: equal values do not establish common identity.

## Depends on

None.

## Proof depends on

None.

## Sources

- [W3C, *Model for Tabular Data and Metadata on the Web* (2015), §§4.4–4.6, 6.4 and 6.6](https://www.w3.org/TR/2015/REC-tabular-data-model-20151217/): row keys, cell values, type-directed parsing and validation. The maps above specialize those distinctions to one count column and make failure explicit; cross-release identity is supplied, not inferred by the standard.
- [Pierce et al., *Software Foundations* 4.0, “Maps: Total and Partial Maps”, Partial Maps](https://softwarefoundations.cis.upenn.edu/sf-4.0/Maps.html): an optional lookup distinguishes an absent entry from a stored value. Here the stored value has a separate missing tag.
