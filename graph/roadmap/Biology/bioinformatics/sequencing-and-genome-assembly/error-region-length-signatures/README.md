# Error-region length signatures

## k-mers, k-counts and error regions

- [`k`-count](k-count.md)
- [Solid `k`-mer](is-solid.md)
- [Error region](is-error-region.md)
- [Tail region](is-tail.md)
- [Length of a region](region-length.md)

## Single-nucleotide errors

- [Type of a single-nucleotide error](error-type.md)
- [Single-nucleotide error](single-error.md)
- [Preserved window](preserved.md)
- [Weak windows caused by the error](caused-by.md)

## Windows

- [Letters of a window](get-elem-lmer.md)
- [Windows as entries of the `k`-mer list](get-elem-kmers.md)
- [Equal windows](lmer-eq-lmer-iff.md)

## The windows an error spoils

- [Windows spoiled by a substitution](not-preserved-rep-iff.md)
- [Windows spoiled by an insertion](not-preserved-ins-iff.md)
- [Windows spoiled by a deletion](not-preserved-del-iff.md)
- [Long insertion runs spoil nothing](preserved-of-ins-of-lt.md)
- [Long deletion runs spoil nothing](preserved-of-del-of-le.md)

## Lemma 1: the length of an error region

- [Lemma 1, substitution](region-length-of-rep.md)
- [Lemma 1, insertion](region-length-of-ins.md)
- [Lemma 1, deletion](region-length-of-del.md)

## The correction and the ambiguous cases

- [Correction of an insertion](eq-erase-idx-of-ins.md)
- [Correction of a deletion](eq-insert-idx-of-del.md)
- [Short regions determine the error](error-type-eq-and-eq-of-region-length-ad.md)
- [The ambiguous cases](ambiguous-of-error-type-ne.md)

## Both ambiguous cases occur

- [A substitution and an insertion `Ins_1` give the same region](exists-ambiguous-rep-ins-one.md)
- [An insertion `Ins_2` and a deletion `Del_0` give the same region](exists-ambiguous-ins-two-del-zero.md)
