# Varieties of languages

A *variety of regular languages* assigns to each finite alphabet a class of languages over it such that every member is regular, every class contains the empty language, and the classes are closed under complement, finite union, left and right quotients by words, and inverse images under monoid morphisms between the free monoids of two finite alphabets. By complement, each class also contains the language of all words. Requiring regularity excludes the family of all languages, and requiring the empty language excludes the empty family.

The following notions are not part of this definition. Pin states the definition for $*$-classes of recognizable languages: each class is a Boolean algebra, closed under inverse images of monoid morphisms and under the quotients $a^{-1} L = \{w : aw \in L\}$ and $L a^{-1} = \{w : wa \in L\}$ by letters $a$. Dropping closure under complement gives *positive* $*$-varieties, and the same definitions over $A^+$ with semigroup morphisms give $+$-varieties.

## Sources

- S. Eilenberg, *Automata, Languages, and Machines*, Vol. B, Chapter VII, §3, pp. 192–194 (Theorem 3.2 and the definition following it). Requiring the empty language in each class explicitly is the convention adopted here, not a verbatim clause of the cited closure conditions.
- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 4.2, the definitions of classes of recognizable languages, positive varieties and varieties, and of $*$-classes and $*$-varieties.
