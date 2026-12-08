# Write-ahead data journaling

The protocol uses a bounded asynchronous disk with arbitrary whole-block payload values and a finite, explicit journal order. Each transaction has a finite list of updates with distinct home addresses outside the journal, and uses consecutive journal slots, one for its begin record, each payload record, and its commit record. Those slots must contain an empty record in every possible crash outcome of the initial disk; duplicate journal addresses are rejected.

In write-ahead data journaling, a transaction that updates a set of blocks first writes to the journal a transaction-begin block, the new contents of the data and metadata blocks, and then a transaction-end (commit) block; only after the commit block is durable are the blocks written to their home locations (checkpointing), after which the journal space is freed. Begin and payload writes are made durable by a completed global synchronization before the commit write is issued. A completed global synchronization makes the commit durable before checkpointing. Checkpoint writes are globally synchronized before reclamation; freeing means writing an empty record to every used journal slot and synchronizing those writes, while preserving allocation. Writes to missing or out-of-range addresses fail, and an unavailable transaction is rejected.

After a crash, recovery scans the journal and replays, in order, every transaction whose commit block is present, and ignores transactions without a commit block. Here a recognized transaction is a contiguous begin/payload/commit fragment whose records carry matching transaction identifiers; incomplete or malformed fragments are ignored. Recovery reads the post-crash disk in the supplied journal order and preserves both transaction order and payload order when writing the recorded whole data and metadata contents to their home locations. Missing or out-of-range reads or writes fail; duplicate journal addresses or replay addresses within the journal are rejected. Successful replay is globally synchronized and retains the journal records. Crash followed by recovery consists of one crash followed by recovery, with no additional crash during recovery.

## Expansion

Statement prerequisites:

- [A crash model of disks with volatile caches](the-asynchronous-disk-model-of-crash-hoare-logic.md)

## Sources

- R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*, Arpaci-Dusseau Books, 2018, <https://pages.cs.wisc.edu/~remzi/OSTEP/>
