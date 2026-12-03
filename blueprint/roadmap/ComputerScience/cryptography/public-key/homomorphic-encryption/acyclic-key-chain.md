# Acyclic chain of encrypted secret keys

Given a public-key bit-encryption scheme and
a binary secret-key encoding, draw `L + 1` independent key pairs from key generation.
Conditional on those draws, independently encrypt each bit of each of the first `L` secret
keys under the next public key. Return the key pairs and the links in index order. A link is
empty if its encoded secret is empty; depth zero gives one key pair and no links. This is the
key-chain component of Gentry (STOC 2009, p. 171, leveled key generation; thesis §4.1,
pp. 46–47), with the direction of indexing reversed.
