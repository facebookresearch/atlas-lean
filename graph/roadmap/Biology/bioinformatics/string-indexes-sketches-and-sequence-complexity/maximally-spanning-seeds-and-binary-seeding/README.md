# Maximally spanning seeds and binary seeding

- [Seed triples](seed.md)
- [Seeds of a query and a reference](is-seed.md)
- [Coverage of a query position](covers.md)
- [Fully covering seed sets](is-fully-covering.md)
- [Non-enclosed seeds](is-non-enclosed.md)
- [Leftmost query start of a seed set](seeds-begin.md)
- [Rightmost query end of a seed set](seeds-end.md)
- [All seeds of a query and a reference](seeds.md)
- [Maximally spanning seed sets](is-maximally-spanning.md)
- [Backward extension of an occurrence list](extend-backward.md)
- [Forward extension of an occurrence list](extend-forward.md)
- [Maximal backward extension](max-backward.md)
- [Forward extension by a list of characters](extend-forward-while.md)
- [Maximal forward extension](max-forward.md)
- [Occurrences of the character at a query position](start-occurrences.md)
- [Backward, then forward](backward-forward.md)
- [Forward, then backward](forward-backward.md)
- [Seeds over one query interval](seeds-of.md)
- [Maximally spanning seeds at a query position](maximally-spanning.md)
- [Span of the two extensions](maximally-spanning-span.md)
- [Backward extension never moves right](max-backward-fst-le.md)
- [Forward extension never moves left](le-extend-forward-while-fst.md)
- [The span starts at or before the position](maximally-spanning-span-fst-le.md)
- [The span ends after the position](lt-maximally-spanning-span-snd.md)
- [Binary seeding](binary-seeding.md)

## Seeds

- [Membership in the set of all seeds](mem-seeds-iff.md)
- [Full coverage needs the query characters in the reference](mem-of-is-fully-covering.md)

## The index operations

- [Backward extension prepends a character](mem-extend-backward-occurrences.md)
- [Forward extension appends a character](mem-extend-forward-occurrences.md)

## Maximally spanning seeds

- [The procedure returns seeds covering the position](is-seed-of-mem-maximally-spanning.md)
- [When the procedure returns seeds](maximally-spanning-nonempty-iff.md)
- [Corollary 1: the procedure is maximally spanning](is-maximally-spanning-maximally-spanning.md)
- [The span joins the two extension intervals](maximally-spanning-span-eq-min-max.md)
- [The output spans the two extension intervals](seeds-begin-seeds-end-maximally-spanning.md)
- [Seeds enclosing an output seed share its query interval](eq-of-mem-maximally-spanning-of-le.md)
- [Output seeds are non-enclosed among seeds over other intervals](is-non-enclosed-of-mem-maximally-spannin.md)

## Binary seeding

- [Binary seeding returns seeds](is-seed-of-mem-binary-seeding.md)
- [Binary seeding is fully covering](is-fully-covering-binary-seeding.md)
- [Recursive calls of binary seeding](binary-seeding-call.md)
- [The remainders are shorter](binary-seeding-remainders-lt.md)
- [Corollary 2: binary seeding terminates](well-founded-binary-seeding-call.md)
