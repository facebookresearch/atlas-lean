# Partially and fully retroactive data structures

Fix types of timestamps, updates, and states. A retroactive request belongs to either the
partial or the full interface, and its type specifies the type of its response. Both
interfaces have the following requests:

- **Insert:** supply a timestamp and an update. A successful insertion has a unit response.
- **Delete:** supply the timestamp of the update to erase. A successful deletion has a unit
  response.
- **Present query:** supply a function from states to a response type (in the same Lean
  universe as the state type). The query reads the state after all recorded updates.

Only the full interface has a **historical query**. It supplies both a timestamp and a
function from states to a response type of the same universe. The function reads the
state after the updates at or before that timestamp. This is a restriction on which
requests the interface admits, not a check made when executing a request. The request
type does not store a history or decide whether a particular request succeeds.

## Related topics

- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)
- [Specification of the reference machine on legal histories](run-spec.md)

## Sources

- E. D. Demaine, J. Iacono and S. Langerman, [Retroactive data structures](https://doi.org/10.1145/1240233.1240236),
  *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §§2.1–2.2, for the partial and full
  interfaces. [Authors' copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf).
