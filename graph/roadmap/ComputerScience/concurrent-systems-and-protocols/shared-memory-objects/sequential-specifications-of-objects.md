# Prefix-closed sequential specifications

Fix sets of operation names, arguments and results. A *prefix-closed sequential specification* of one object is a set of finite sequences of completed operations of that object, each operation labelled by its name, its argument and its result, called the *legal* sequences, such that every prefix of a legal sequence is legal. The empty set is allowed; if some sequence is legal, then so is the empty sequence.

## Remarks

The source's claims beyond the statement above. Herlihy and Wing write: "Many conventional techniques exist for defining sequential specifications. In this paper, we use the axiomatic style of Larch [19], in which an object's sequential history is summarized by a value, which (informally speaking) reflects the object's state at the end of the history." and "An operation is total if, like Enq, it is defined for every object value, otherwise it is partial, like Deq which is left undefined for the empty queue." (Section 2.1, p. 468).

## Sources

- M. P. Herlihy and J. M. Wing, "Linearizability: a correctness condition for concurrent objects", *ACM Transactions on Programming Languages and Systems* 12(3):463–492, 1990, Section 2.1
