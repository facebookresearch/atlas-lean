# Controller

A local controller: addresses depend only on the round, processor index and its
own registers; the write and register updates may also use its single read result.
One round charges one read, one local transition and at most one write per processor,
as in `PramProg`. Registers have fixed word capacity; there is no global-memory oracle.
