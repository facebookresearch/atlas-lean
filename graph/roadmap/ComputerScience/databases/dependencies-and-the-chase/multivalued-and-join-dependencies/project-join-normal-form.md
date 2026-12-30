# Project-join normal form

Let $U$ be a finite set of attributes, $D$ a set of values, and $\Sigma$ a finite set of functional, multivalued and join dependencies over $U$; a set of dependencies over $U$ *implies* a dependency over $U$ when the dependency holds in every finite relation over $U$ with values in $D$ that satisfies the set. The schema
$(U, \Sigma)$ is in *project-join normal form* (PJ/NF) when every join dependency implied by $\Sigma$ is implied by the key
dependencies $X \to U$ implied by $\Sigma$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Exercise 11.6 (p. 267), crediting the notion to Fagin (1979).
