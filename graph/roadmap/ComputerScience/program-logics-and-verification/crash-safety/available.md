# Available

A transaction is available on a disk for a journal (a list of addresses) when: the journal has
no repeated address; the transaction's slots occur consecutively in the journal; there are exactly
two more slots than updates (one per begin, payload and commit record); the updates' home addresses
are distinct and none lies in the journal; and every slot reads `empty` in every possible crash
outcome of the disk. The predicate does not require home addresses to be present.
