# A Chinese Wall write needs every readable object in the same dataset or sanitized

In
the Chinese Wall model `model`, with labels `coi` and `company` such that objects in the same
company dataset belong to the same conflict-of-interest class, fix a company dataset `yo` and a
conflict-of-interest class `xo` such that an object's dataset is `yo` if and only if its class
is `xo`. Suppose that write access to an object `b` by a subject `u` in the history `N` is
permitted by the $*$-property `WritePermitted`. Then for every transition of `model` for a
request by `u` for `b`, with either outcome, from `N` to a history `N'`, every object `a` with
`N' u a = true`, that is, every object that `u` can read, satisfies `company a = company b` or
contains sanitized information, `company a = yo`. So a subject may write to an object only if
every object it can read is either in the same company dataset or sanitized.

## Sources

- David F.C. Brewer and Michael J. Nash, “The Chinese Wall security policy”, Annex A, “Sanitized information”, p. 213, Axiom 6, from which this is derived.
