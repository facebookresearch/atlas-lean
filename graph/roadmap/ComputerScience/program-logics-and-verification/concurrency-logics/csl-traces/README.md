# Trace semantics of concurrent separation logic

Brookes uses the same action traces twice. Globally, a process runs on the
whole heap. Locally, acquiring or releasing a resource changes which part of
the heap the process owns. The connection between the two interpretations
lets one read a local specification as a guarantee about a global execution.

- [Action traces of parallel heap commands](command-traces.md)
- [Resource contexts and local validity](local-validity.md)
- [Derivations in concurrent separation logic](derivations.md)
- [Connection between global and local traces](trace-connection.md)
- [Race freedom and partial correctness from local validity](race-freedom.md)
- [From derivability to local validity](derivation-soundness.md)

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §§4, 10–13.
  All Brookes locators below this folder use the author's pagination and numbering.
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
