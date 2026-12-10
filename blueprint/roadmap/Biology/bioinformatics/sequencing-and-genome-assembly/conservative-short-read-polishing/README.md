# Conservative short-read polishing

## Pileup entries of an alignment

- [Pileup entries of an alignment](entries.md)
- [One entry per assembly letter](length-entries.md)
- [End trimming](trim-end.md)
- [Trimming keeps a prefix](trim-end-prefix.md)
- [Alignment of a read to the assembly](read-alignment.md)
- [Covered position](covers.md)
- [Pileup entry of an alignment](pileup-entry.md)
- [Pileup entries lie in the alignment](covers-of-pileup-entry-eq-some.md)

## Pileup and fractional depth

- [Pileup](pileup-list.md)
- [Count of an entry](count.md)
- [Entries of the pileup](pileup.md)
- [Fractional depth contributed by a read](read-depth.md)
- [Fractional depth](depth.md)

## The polishing rule

- [Thresholds of the rule](params.md)
- [Default thresholds](default.md)
- [Valid entry](is-valid.md)
- [Invalid entry](is-invalid.md)
- [The rule changes the call](changes-to.md)
- [Polished call](polished-call.md)
- [Polished assembly](polish.md)

## Repeats

- [Read aligned once to each copy](aligns-once-to-each.md)

## Counts and depth

- [Membership in the pileup](mem-pileup.md)
- [Positive counts](count-pos-iff.md)
- [Counts of the pileup](sum-count-pileup.md)
- [Size of the pileup](length-pileup-list.md)
- [Count as a sum over reads](count-eq-sum.md)
- [Nonnegative read depth](read-depth-nonneg.md)
- [Nonnegative depth](depth-nonneg.md)

## Counts against depth

- [Pileup size equals depth](length-pileup-list-eq-depth.md)
- [Counts equal depth for uniquely aligned reads](sum-count-eq-depth.md)

## Valid and invalid entries

- [Valid entries lie in the pileup](mem-pileup-of-is-valid.md)
- [At most one valid entry](eq-of-is-valid-of-is-valid.md)
- [Neither valid nor invalid](not-is-valid-and-not-is-invalid-iff.md)
- [Valid entries are not invalid](not-is-invalid-of-is-valid.md)

## The polished call

- [The rule without its uniqueness clause](changes-to-iff.md)
- [The rule names at most one entry](changes-to-unique.md)
- [Polished call when the rule applies](polished-call-eq-of-changes-to.md)
- [Polished call when the rule does not apply](polished-call-eq-of-forall-not-changes-t.md)
- [An intermediate entry blocks every change](polished-call-eq-of-not-is-valid-of-not.md)
- [Low counts leave the call](polished-call-eq-of-forall-count-le.md)
- [Unchanged assembly](polish-eq-self.md)

## Reads aligned to the copies of a repeat

- [Read depth at a copy](read-depth-eq-of-aligns-once-to-each.md)
- [No depth away from the alignments](read-depth-eq-zero.md)
- [A read adds depth one over its copies](sum-read-depth-eq-one.md)
- [Depth at the copies of a repeat](depth-eq-of-copies.md)
- [Depths at the copies add up to the reads](sum-depth-eq-of-copies.md)
- [Every copy sees the full count](count-eq-of-copies.md)
