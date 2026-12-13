# Ordered databases

A database is *ordered* if it includes a designated binary relation $\mathrm{succ}$ that provides a successor relation on the constants occurring in the database. A query on an ordered database is a query whose input database schema contains $\mathrm{succ}$ and that ranges only over the ordered instances of its input schema. Such a query is *total* if it is defined on every ordered instance of its input schema. Instances of such a query are encoded with respect to the enumeration of constants given by $\mathrm{succ}$.

An ordered database *with min and max* also includes unary relations $\mathrm{min}$ and $\mathrm{max}$ containing the smallest and the largest constant.

## Depends on

- [Queries and query complexity classes](queries-and-query-complexity-classes.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 17.4, pp. 447–448; Section 15.4, p. 405 (ordered databases with min and max).
