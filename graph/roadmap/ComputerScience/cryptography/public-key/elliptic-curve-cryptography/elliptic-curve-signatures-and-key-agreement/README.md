# Elliptic-curve signatures and key agreement

ECDSA and EdDSA, public-key validation, cofactor Diffie–Hellman, tripartite key agreement from a pairing, and the linear relation given by known nonce bits.

- [Scalar](scalar.md)
- [Is NISTConversion](is-nistconversion.md)
- [Hash To Integer](hash-to-integer.md)
- [Sign Attempt](sign-attempt.md)
- [Verify](verify.md)
- [Nonce Generator](nonce-generator.md)
- [ECDSA](ecdsa.md)
- [Correctness of ECDSA](ecdsa-correctness.md)
- [Elliptic-curve public key validation](elliptic-curve-public-key-validation.md)
- [Elliptic-curve cofactor Diffie–Hellman](elliptic-curve-cofactor-diffie-hellman.md)
- [The twisted Edwards group law for EdDSA](eddsa-twisted-edwards-group.md)
- [EdDSA parameters](eddsa-parameters.md)
- [EdDSA point encoding](eddsa-point-encoding.md)
- [EdDSA key expansion](eddsa-key-expansion.md)
- [EdDSA signing](eddsa-signing.md)
- [EdDSA](eddsa.md)
- [Correctness of EdDSA verification](eddsa-verification-correctness.md)
- [Tripartite Diffie–Hellman from a pairing](tripartite-diffie-hellman-from-a-pairing.md)
- [Known low bits of an (EC)DSA nonce give a linear relation for the key](known-nonce-bits-give-a-linear-relation-for-the-key.md)

## EdDSA variants

The generic scheme uses the same hash for key expansion, nonce derivation and challenges. Plain Ed25519 uses SHA-512. Ed25519ctx and Ed25519ph also use SHA-512 for key expansion, but prepend the domain string $\mathrm{dom2}(F,C)$ to the nonce and challenge inputs. Ed448 and Ed448ph use SHAKE256 with 114 octets of output, with no prefix for key expansion and $\mathrm{dom4}(F,C)$ for the other two inputs.

In the domain strings of RFC 8032, Section 2, $C$ is a context of at most 255 octets. The flag $F$ is $0$ for Ed25519ctx and Ed448 and $1$ for Ed25519ph and Ed448ph. Ed25519ph prehashes the message with SHA-512 and Ed448ph with SHAKE256 with 64 octets of output. The other three variants use the message itself.

The check that the response is less than the base point order rules out changing a signature by adding a positive multiple of that order to the response.

## Sources

- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 2, 5.1, 5.1.5–5.1.7, 5.2, 5.2.5–5.2.7 and 8.4.
