# Concurrent-history operations

A completed operation in a history is an invocation and a later response at two positions in that history. They have the same process and object, and no event of that process lies between them. In a well-formed history this pairs the invocation with its next matching response.

## Idea

A history can interleave several processes, and two different calls can have identical labels. Keeping the event positions distinguishes those calls. The process projection isolates each process's own sequence; the original positions still determine whether one completed operation ends before another begins.

## Statements

- [Completed operation occurrences](completed-op.md)
- [Invocation and response kinds](event-kind.md)
- [Events of a concurrent history](event.md)
- [Invocation events](is-invocation.md)
- [Matching invocation and response labels](matches.md)
- [Projection onto one process](project.md)
- [Projection onto one object](project-object.md)
- [Sequential event histories](sequential.md)
- [Well-formed concurrent event histories](well-formed.md)
- [Equivalence of event histories](equivalent.md)
- [Pairing invocation and response occurrences](matches-at.md)
- [Event pairing uses the next event of the process](matches-at-iff-next-matching.md)
- [Pending invocation occurrences](pending.md)
- [A pending invocation is last for its process](pending-iff-last-for-process.md)
- [Completion of an event history](complete.md)
- [Strict real-time order of completed operations](real-time.md)
- [Strict real-time order is irreflexive](real-time-irrefl.md)
- [Strict real-time order is transitive](real-time-trans.md)
- [Position-preserving encoding of a completed operation](to-op-rec.md)
- [Distinct completed operations yield well-formed records](well-formed-map-to-op-rec.md)
- [Completed-operation records preserve real-time order constraints](respects-rt-map-to-op-rec-iff.md)
