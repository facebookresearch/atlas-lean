# Transaction Actions

The normal program of a transaction, as a list of actions: write the begin record and then each
payload record to the transaction's slots, pairing them in order (the pairing stops at the shorter
list), sync, write the commit record to the last slot (address $0$ when there are no slots), sync,
write each update's contents to its home address, sync, write `empty` to every slot, and sync.
